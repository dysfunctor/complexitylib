/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.Uniform
public import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.Accumulate
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration

/-!
# Computing a GKR wiring extension from Boolean wiring

In Claim 4.6, [Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015] compute a wiring
extension in bounded space before delegating its value. Here the grid is the Boolean cube and
the scalar ring is `ZMod p`, as in the existing layered verifier. A binary counter visits the
triples of labels in order. Only matching triples contribute, and the machine reduces the
sum after every term.
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.Complexity Cslib.Complexity.CountingSimulation
open Turing.MultiTapeTM

private def enumeratedAddress {I : Type} (kOut kIn : ℕ) (q : WiringMLEQuery I) (j : ℕ) :
    WiringQuery I :=
  let n := 2 ^ kIn
  ⟨q.index, q.gate, q.layer, binaryWord kOut (j / n / n), binaryWord kIn (j / n % n),
    binaryWord kIn (j % n)⟩

private def wiringWeight {I : Type} (q : WiringMLEQuery I) (a : WiringQuery I) : ℕ :=
  (evalIndicatorMod q.modulus a.outGate q.z * evalIndicatorMod q.modulus a.leftGate q.y *
    evalIndicatorMod q.modulus a.rightGate q.w) % max q.modulus 1

private def wiringTerm {I : Type} (wiring : WiringQuery I → Bool)
    (kOut kIn : ℕ) (q : WiringMLEQuery I) (j : ℕ) : ℕ :=
  let a := enumeratedAddress kOut kIn q j
  if wiring a then wiringWeight q a else 0

/-- Number of Boolean triples in a wiring query. The circuit uses bit-widths as layer sizes. -/
@[expose] def LayeredCircuit.wiringTripleCount (C : LayeredCircuit) (i : ℕ) : ℕ :=
  2 ^ C.width (i + 1) * 2 ^ C.width i * 2 ^ C.width i

/-- Stream the wiring predicate over triples of Boolean labels, reducing the interpolation sum
modulo the query modulus after every triple. The modulus-zero convention returns zero. -/
def evalWiringByEnumeration {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (q : WiringMLEQuery I) : ℕ :=
  modSum (fun (u : WiringMLEQuery I × ℕ) =>
    wiringTerm wiring ((C u.1.index).width (u.1.layer + 1)) ((C u.1.index).width u.1.layer) u.1 u.2)
    (fun u => max u.modulus 1) (fun u => (C u.index).wiringTripleCount u.layer) q

private theorem sum_range_pair {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → ℕ → M) :
    (∑ j ∈ Finset.range (a * b), f (j / b) (j % b)) =
      ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, f x y := by
  simp_rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin (a * b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  exact (e.sum_comp (fun t => f t.1.val t.2.val)).trans (Fintype.sum_prod_type _)

/-- On a valid layer the streamed evaluator agrees with the wiring MLE, for every Boolean
wiring program that recognizes the circuit's edges on these labels. -/
theorem natCast_evalWiringByEnumeration {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : WiringMLEQuery I) [NeZero q.modulus]
    (hw : ∀ (a : Fin ((C q.index).width (q.layer + 1)) → Bool)
      (b c : Fin ((C q.index).width q.layer) → Bool),
      wiring ⟨q.index, q.gate, q.layer, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
        (C q.index).isWiring q.gate q.layer a b c) :
    ((evalWiringByEnumeration C wiring q : ℕ) : ZMod q.modulus) =
      eval (Sum.elim (vecOfList q.modulus ((C q.index).width (q.layer + 1)) q.z)
        (Sum.elim (vecOfList q.modulus ((C q.index).width q.layer) q.y)
          (vecOfList q.modulus ((C q.index).width q.layer) q.w)))
        (multilinearExtension ((C q.index).wiringPred (R := ZMod q.modulus) q.gate q.layer)) := by
  classical
  let L := C q.index
  let n := 2 ^ L.width q.layer
  let m := 2 ^ L.width (q.layer + 1)
  let term (a b c : List Bool) : ℕ :=
    if wiring ⟨q.index, q.gate, q.layer, a, b, c⟩ then
      (evalIndicatorMod q.modulus a q.z * evalIndicatorMod q.modulus b q.y *
        evalIndicatorMod q.modulus c q.w) %
        max q.modulus 1 else 0
  have hm : max q.modulus 1 = q.modulus := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [evalWiringByEnumeration, modSum_eq_sum_mod, hm, ZMod.natCast_mod, Nat.cast_sum]
  change (∑ j ∈ Finset.range (m * n * n), (term (binaryWord (L.width (q.layer + 1)) (j / n / n))
    (binaryWord (L.width q.layer) (j / n % n)) (binaryWord (L.width q.layer) (j % n)) :
      ZMod q.modulus)) = _
  rw [sum_range_pair (m * n) n (fun j c => (term (binaryWord (L.width (q.layer + 1)) (j / n))
    (binaryWord (L.width q.layer) (j % n)) (binaryWord (L.width q.layer) c) : ZMod q.modulus))]
  rw [sum_range_pair m n (fun a b => ∑ c ∈ Finset.range n,
    (term (binaryWord (L.width (q.layer + 1)) a) (binaryWord (L.width q.layer) b)
      (binaryWord (L.width q.layer) c) : ZMod q.modulus))]
  rw [sum_binaryWord _ (fun a => ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n,
    (term a (binaryWord (L.width q.layer) b)
      (binaryWord (L.width q.layer) c) : ZMod q.modulus))]
  rw [L.eval_multilinearExtension_wiringPred]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_binaryWord _ (fun b => ∑ c ∈ Finset.range n,
    (term (List.ofFn a) b (binaryWord (L.width q.layer) c) : ZMod q.modulus))]
  conv_lhs =>
    arg 2
    ext b
    rw [sum_binaryWord _ (fun c => (term (List.ofFn a) (List.ofFn b) c : ZMod q.modulus))]
  simp only [term, hw, LayeredCircuit.isWiring, decide_eq_true_eq, hm, apply_ite
    (Nat.cast : ℕ → ZMod q.modulus), Nat.cast_zero, ZMod.natCast_mod, Nat.cast_mul,
    natCast_evalIndicatorMod]
  by_cases hg : L.gate q.layer a = q.gate
  · simp [L, hg, ite_and, Finset.sum_ite_irrel]
  · simp [L, hg]

/-- Each nonzero modulus yields the canonical residue, including for nonprime moduli. -/
theorem evalWiringByEnumeration_lt {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : WiringMLEQuery I) (hp : 0 < q.modulus) :
    evalWiringByEnumeration C wiring q < q.modulus := by
  rw [evalWiringByEnumeration, modSum_eq_sum_mod, max_eq_left hp]
  exact Nat.mod_lt _ hp

/-- Explicit modular-sum specification of `evalWiringByEnumeration` over all enumerated Boolean
label triples. -/
theorem evalWiringByEnumeration_eq {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : WiringMLEQuery I) :
    evalWiringByEnumeration C wiring q =
      (∑ j ∈ Finset.range ((C q.index).wiringTripleCount q.layer),
        let kOut := (C q.index).width (q.layer + 1)
        let kIn := (C q.index).width q.layer
        let n := 2 ^ kIn
        let a : WiringQuery I := ⟨q.index, q.gate, q.layer,
          binaryWord kOut (j / n / n), binaryWord kIn (j / n % n),
          binaryWord kIn (j % n)⟩
        if wiring a then
          (evalIndicatorMod q.modulus a.outGate q.z *
            evalIndicatorMod q.modulus a.leftGate q.y *
            evalIndicatorMod q.modulus a.rightGate q.w) % max q.modulus 1
        else 0) % max q.modulus 1 :=
  modSum_eq_sum_mod _ _ _ q

section Runtime

open Cslib.GenericRAM ComputableInPolyTime

variable {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
variable {wiring : WiringQuery I → Bool}

private theorem address_weight_pt {encLayer : ℕ ↪ List Bool}
    (hwidth : ComputableInPolyTime (fun p : I × ℕ => (C p.1).width p.2)
      (encProd encI encLayer) encUnary)
    (hsucc : ComputableInPolyTime Nat.succ encLayer encLayer) :
    let address := fun u : WiringMLEQuery I × ℕ =>
      enumeratedAddress ((C u.1.index).width (u.1.layer + 1)) ((C u.1.index).width u.1.layer)
        u.1 u.2
    ComputableInPolyTime address (encProd (encWiringMLEQuery I encI encLayer) encNat)
      (encWiringQuery I encI encLayer) ∧
    ComputableInPolyTime (fun u => wiringWeight u.1 (address u))
      (encProd (encWiringMLEQuery I encI encLayer) encNat) encNat := by
  let encQ := encWiringMLEQuery I encI encLayer
  have hq := fst encQ encNat
  have hj := snd encQ encNat
  have hi := encWiringMLEQuery_layer_polyTime I encI encLayer hq
  have hidx := encWiringMLEQuery_index_polyTime I encI encLayer hq
  have hp := encWiringMLEQuery_modulus_polyTime I encI encLayer hq
  have hIn := hwidth.comp (hidx.prod hi)
  have hOut := hwidth.comp (hidx.prod (hsucc.comp hi))
  have hn := binary_two_pow.comp hIn
  have ha := binaryWord_polyTime hOut (binary_div' (binary_div' hj hn) hn)
  have hb := binaryWord_polyTime hIn (binary_mod' (binary_div' hj hn) hn)
  have hc := binaryWord_polyTime hIn (binary_mod' hj hn)
  have haWeight := computableInPolyTime_evalIndicatorMod hp ha
    (encWiringMLEQuery_z_polyTime I encI encLayer hq)
  have hbWeight := computableInPolyTime_evalIndicatorMod hp hb
    (encWiringMLEQuery_y_polyTime I encI encLayer hq)
  have hcWeight := computableInPolyTime_evalIndicatorMod hp hc
    (encWiringMLEQuery_w_polyTime I encI encLayer hq)
  exact ⟨encWiringQuery_mk_polyTime I encI encLayer hidx
      (encWiringMLEQuery_gate_polyTime I encI encLayer hq) hi ha hb hc,
    binary_mod' (binary_mul' (binary_mul' haWeight hbWeight) hcWeight) (binary_max' hp (const 1))⟩

private theorem wiringTripleCount_pt {encLayer : ℕ ↪ List Bool}
    (hwidth : ComputableInPolyTime (fun p : I × ℕ => (C p.1).width p.2)
      (encProd encI encLayer) encUnary)
    (hsucc : ComputableInPolyTime Nat.succ encLayer encLayer) :
    ComputableInPolyTime (fun q : WiringMLEQuery I => (C q.index).wiringTripleCount q.layer)
      (encWiringMLEQuery I encI encLayer) encNat := by
  have hi := encWiringMLEQuery_layer_polyTime I encI encLayer id'
  have hidx := encWiringMLEQuery_index_polyTime I encI encLayer id'
  have hn := binary_two_pow.comp (hwidth.comp (hidx.prod hi))
  have hm := binary_two_pow.comp (hwidth.comp (hidx.prod (hsucc.comp hi)))
  exact binary_mul' (binary_mul' hm hn) hn

/-- The native machine runs in time polynomial in the query length times the number of wiring
triples, and in space polynomial in the query length. The triple count may be exponential in
that length. The boolean wiring program is the one supplied by log-space uniformity. -/
theorem computableInO_evalWiringByEnumeration (hu : LayeredCircuit.IsLogSpaceUniform encI C)
    (hw : ComputableInLogSpace wiring (encWiringQuery I encI encUnary) encBool) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧
      ComputableInOWithOutput (evalWiringByEnumeration C wiring)
        (encWiringMLEQuery I encI encUnary) encNat
        (fun q => ((C q.index).wiringTripleCount q.layer + 1) *
          P ((encWiringMLEQuery I encI encUnary q).length))
        (fun q => P ((encWiringMLEQuery I encI encUnary q).length)) := by
  let encQ := encWiringMLEQuery I encI encUnary
  let count (q : WiringMLEQuery I) := (C q.index).wiringTripleCount q.layer
  have hsucc : ComputableInPolyTime Nat.succ encUnary encUnary := unary_add' id' (const 1)
  have hcount := wiringTripleCount_pt hu.width_polyTime hsucc
  have hmod := binary_max' (encWiringMLEQuery_modulus_polyTime I encI encUnary id') (const 1)
  obtain ⟨ha, hv⟩ := address_weight_pt hu.width_polyTime hsucc
  have ht := ite' (hw.computableInPolyTime.comp ha) hv (const 0)
  obtain ⟨p, hp, hmono, hstep⟩ := exists_mono_poly_cert ht
  let bound (q : WiringMLEQuery I) := p (2 * (encQ q).length + 1 + (encNat (count q)).length)
  have hlen (q : WiringMLEQuery I) (i : ℕ) (hi : i < count q) :
      (encProd encQ encNat (q, i)).length ≤
        2 * (encQ q).length + 1 + (encNat (count q)).length := by
    simp only [length_encProd]
    have := length_encNat_mono hi.le
    omega
  obtain ⟨a, d, heval⟩ := exists_computableInO_modSum hmod hcount (NativeCertificate.ofPolyTime ht)
    (fun q => by omega)
    (fun q i _ => by
      dsimp only [wiringTerm, wiringWeight]
      split <;> first | exact Nat.mod_lt _ (by omega) | omega)
    bound bound (fun q i hi => (hstep (q, i)).1.trans (hmono (hlen q i hi)))
    (fun q i hi => (hstep (q, i)).2.trans (hmono (hlen q i hi)))
  obtain ⟨b, e, hbe⟩ :=
    (show PolyBounded (fun q => (encQ q).length) bound by growth_poly).exists_le
  refine ⟨fun n => a * (n + 1) ^ d + b * (n + 1) ^ e, by fun_prop,
    heval.mono_le (fun q => Nat.mul_le_mul_left _ (Nat.add_le_add_left (hbe q) _))
      (fun q => Nat.add_le_add_left (hbe q) _)⟩

/-- With binary layers, polynomial-time access to their unary widths suffices for the
Boolean-cube wiring sum to run in polynomial space. Each Boolean wiring lookup may itself use
polynomial space in the compact query. -/
theorem computableInPolySpace_evalWiringByEnumeration_binaryLayer
    (hwidth : ComputableInPolyTime (fun p : I × ℕ => (C p.1).width p.2)
      (encProd encI encNat) encUnary)
    (hw : ComputableInPolySpace wiring (encWiringQuery I encI encNat) encBool) :
    ComputableInPolySpace (evalWiringByEnumeration C wiring)
      (encWiringMLEQuery I encI encNat) encNat := by
  have hsucc : ComputableInPolyTime Nat.succ encNat encNat := binary_add' id' (const 1)
  obtain ⟨ha, hv⟩ := address_weight_pt hwidth hsucc
  exact computableInPolySpace_modSum
    (binary_max' (encWiringMLEQuery_modulus_polyTime I encI encNat id') (const 1))
    (wiringTripleCount_pt hwidth hsucc)
    ((hw.comp (.of_polyTime ha)).ite (.of_polyTime hv) (.of_polyTime (const 0))) (fun _ => by omega)

end Runtime

end Cslib.Interactive.GKR
