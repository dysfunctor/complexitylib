/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagBuildPolyTime
import all CslibFrontier.Computability.WordRAM.Trace.BroadcastSourceCode
import all CslibFrontier.Computability.Circuit.Boolean.CircuitDag
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial-time descent queries on an augmented circuit DAG

The cache and wire-renaming lemmas give unconditional polynomial-time algorithms for
`Dag.argDesc` and `Dag.outSupportDesc`. Output and gate queries share the continuation
machine `outRun`. The bounded programs `outDescBounded` and `gateDescBounded` agree with
their recursive specifications when the supplied clock covers `Dag.outSteps`.

The inverse query for a list of possible outputs is in `CircuitDagPrePolyTime`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM.RegisterTrace.Compiler
open Circuit (argSlots shiftCodeWire length_balancedCode balancedCode_eq_balancedFold)

section FamilyLookup

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F]

/-- Family slot lookup unfolds to the `dagLocate` search. -/
private theorem argAt_eq_locate (fam : F) (m k : ℕ) :
    DagCodeFamily.argAt fam m k =
      if k < memberAritySum fam m then
        ((argSlots (DagCodeFamily.member fam (dagLocate (memberAritySum fam) m k)).1)[k -
            memberAritySum fam (dagLocate (memberAritySum fam) m k)]?).map
          (dagSlotShift (memberSizeSum fam (dagLocate (memberAritySum fam) m k)))
      else none := rfl

/-- Family output lookup unfolds to the `dagLocate` search. -/
private theorem outAt_eq_locate (fam : F) (n k o : ℕ) :
    DagCodeFamily.outAt fam n k o =
      if o < memberOutputSum fam k then
        ((DagCodeFamily.member fam (dagLocate (memberOutputSum fam) k o)).2[o -
            memberOutputSum fam (dagLocate (memberOutputSum fam) k o)]?).map
          (shiftCodeWire n (memberSizeSum fam (dagLocate (memberOutputSum fam) k o)))
      else none := rfl

/-- Family gate lookup unfolds to the `dagLocate` search. -/
private theorem gateAt_eq_locate (fam : F) (n k g : ℕ) :
    DagCodeFamily.gateAt fam n k g =
      if g < memberSizeSum fam k then
        ((DagCodeFamily.member fam (dagLocate (memberSizeSum fam) k g)).1[g -
            memberSizeSum fam (dagLocate (memberSizeSum fam) k g)]?).map
          (dagRelabel (shiftCodeWire n (memberSizeSum fam (dagLocate (memberSizeSum fam) k g))))
      else none := rfl

/-- A sum over a range splits at any point into a prefix and an interval. -/
private theorem dag_sum_range_add (f : ℕ → ℕ) (lo len : ℕ) :
    ((List.range (lo + len)).map f).sum =
      ((List.range lo).map f).sum + ((List.range' lo len).map f).sum := by
  rw [List.range_add, List.map_append, List.sum_append, List.range'_eq_map_range, List.map_map]

private theorem dagBalOut_succ (n : ℕ) (fam : F) (sop oop : ℕ) (opOut : ℕ → Option ℕ)
    (fuel lo len o : ℕ) :
    dagBalOut n fam sop oop opOut (fuel + 1) lo len o =
      if len ≤ 1 then (DagCodeFamily.member fam lo).2[o]?
      else (opOut o).map (dagBalWire n fam sop oop opOut fuel lo len) :=
  rfl

end FamilyLookup

/-! ### Section 0: Shared cache, wire-renaming, and balanced-interval PolyTime helpers -/

section BasicHelpers

variable {γ α β δ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {encD : δ ↪ List Bool}

theorem binary_eq' {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => decide (a x = b x)) encIn encBool := by
  have h := binary_beq' ha hb
  refine h.of_enc_eq fun x => ?_
  apply congrArg encBool
  by_cases he : a x = b x <;> simp [he]

theorem dagCache_size_polyTime {K : γ → DagCache} {i : γ → ℕ}
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (K x).size (i x)) encIn encNat :=
  listGetDWithInput (eDagCache_sizes_polyTime hK) hi 0

theorem dagCache_outputCount_polyTime {K : γ → DagCache} {i : γ → ℕ}
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (K x).outputCount (i x)) encIn encNat :=
  listGetDWithInput (eDagCache_outputs_polyTime hK) hi 0

theorem dagCache_arity_polyTime {K : γ → DagCache} {i : γ → ℕ}
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (K x).arity (i x)) encIn encNat :=
  listGetDWithInput (eDagCache_arities_polyTime hK) hi 0

theorem dagBalFuel_polyTime {k : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => dagBalFuel (k x)) encIn encUnary :=
  unary_add' (binary_log_two.comp hk) (const 2)

theorem dagBalSize_polyTime {sop : γ → ℕ} {fam : γ → AugFamily} {lo len : γ → ℕ}
    (hsop : ComputableInPolyTime sop encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hlen : ComputableInPolyTime len encIn encNat) :
    ComputableInPolyTime (fun x => dagBalSize (sop x) (fam x) (lo x) (len x)) encIn encNat := by
  unfold dagBalSize
  exact binary_add'
    (binary_sub' (augFamily_sizeSum_polyTime hfam (binary_add' hlo hlen))
      (augFamily_sizeSum_polyTime hfam hlo))
    (binary_mul' (binary_sub' hlen (const 1)) hsop)

theorem dagBalOutputs_polyTime {oop : γ → ℕ} {fam : γ → AugFamily} {lo len : γ → ℕ}
    (hoop : ComputableInPolyTime oop encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hlen : ComputableInPolyTime len encIn encNat) :
    ComputableInPolyTime (fun x => dagBalOutputs (oop x) (fam x) (lo x) (len x)) encIn encNat := by
  unfold dagBalOutputs
  exact ite_decide (binary_eq' hlen (const 1))
    (binary_sub' (augFamily_outputSum_polyTime hfam (binary_add' hlo (const 1)))
      (augFamily_outputSum_polyTime hfam hlo))
    hoop

theorem dagBalArity_polyTime {aop : γ → ℕ} {fam : γ → AugFamily} {lo len : γ → ℕ}
    (haop : ComputableInPolyTime aop encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hlen : ComputableInPolyTime len encIn encNat) :
    ComputableInPolyTime (fun x => dagBalArity (aop x) (fam x) (lo x) (len x)) encIn encNat := by
  unfold dagBalArity
  exact binary_add'
    (binary_sub' (augFamily_aritySum_polyTime hfam (binary_add' hlo hlen))
      (augFamily_aritySum_polyTime hfam hlo))
    (binary_mul' (binary_sub' hlen (const 1)) haop)

theorem shiftCodeWire_polyTime {n off w : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hoff : ComputableInPolyTime off encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => Circuit.shiftCodeWire (n x) (off x) (w x)) encIn encNat := by
  unfold Circuit.shiftCodeWire
  exact ite_decide (binary_lt' hw hn) hw (binary_add' hw hoff)

theorem replicateWire_polyTime {n sc k q w : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hsc : ComputableInPolyTime sc encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => Circuit.replicateWire (n x) (sc x) (k x) (q x) (w x))
      encIn encNat := by
  unfold Circuit.replicateWire
  exact ite_decide (binary_lt' hw hn)
    (binary_add' (binary_mul' hq hn) hw)
    (binary_add' (binary_add' (binary_mul' hk hn) (binary_mul' hq hsc)) (binary_sub' hw hn))

theorem dagParLeft_polyTime {n p w : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hp : ComputableInPolyTime p encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => dagParLeft (n x) (p x) (w x)) encIn encNat := by
  unfold dagParLeft
  exact ite_decide (binary_lt' hw hn) hw
    (binary_add' (binary_add' hn hp) (binary_sub' hw hn))

theorem dagParRight_polyTime {n p w : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hp : ComputableInPolyTime p encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => dagParRight (n x) (p x) (w x)) encIn encNat := by
  unfold dagParRight
  exact ite_decide (binary_lt' hw hp)
    (binary_add' hn hw)
    (binary_add' (binary_add' hn hp) (binary_sub' hw hp))

private theorem dagSlotShift_apply (s g a : ℕ) : dagSlotShift s (g, a) = (g + s, a) := rfl

theorem dagSlotShift_polyTime {off : γ → ℕ} {p : γ → ℕ × ℕ}
    (hoff : ComputableInPolyTime off encIn encNat)
    (hp : ComputableInPolyTime p encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => dagSlotShift (off x) (p x)) encIn (encProd encNat encNat) := by
  unfold dagSlotShift
  exact (binary_add' (fst' hp) hoff).prod (snd' hp)

theorem optionMapPair {opt : γ → Option α} {f : γ × α → β}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (hf : ComputableInPolyTime f (encProd encIn encA) encB) :
    ComputableInPolyTime (fun x => (opt x).map fun a => f (x, a)) encIn (encOption encB) := by
  have h := optionElimPair hopt (const (encOut := encOption encB) none)
    ((optionSome encB).comp hf)
  refine h.of_enc_eq fun x => ?_
  apply congrArg (encOption encB)
  cases opt x <;> rfl

-- A terminal lookup is the same for explicit code, a generated member and
-- a balanced leaf. Shifting the slot changes only its gate index.
private theorem shiftedSlot_polyTime
    {cd : γ → List (Circuits.Boolean.Op × List ℕ) × List ℕ} {k off : γ → ℕ}
    (hcd : ComputableInPolyTime cd encIn encCode) (hk : ComputableInPolyTime k encIn encNat)
    (hoff : ComputableInPolyTime off encIn encNat) :
    ComputableInPolyTime (fun x => ((argSlots (cd x).1)[k x]?).map (dagSlotShift (off x)))
      encIn (encOption (encProd encNat encNat)) :=
  optionMapPair (listGetElem?_binary (argSlots_polyTime (fst' hcd)) hk)
    (dagSlotShift_polyTime (hoff.comp (fst encIn (encProd encNat encNat)))
      (snd encIn (encProd encNat encNat)))

theorem binary_max' {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => max (a x) (b x)) encIn encNat := by
  have h := ite_decide (binary_le' ha hb) hb ha
  refine h.of_enc_eq fun x => ?_
  apply congrArg encNat
  by_cases hle : a x ≤ b x
  · simp [hle]
  · simp [hle, Nat.max_eq_left (Nat.le_of_not_ge hle)]

theorem le_foldl_max_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldl max 0 :=
  List.le_max_of_mem (List.mem_cons_of_mem 0 h)

/-- Out-of-range queries return zero, so the same maximum bounds every lookup. -/
theorem getD_zero_le_foldl_max (l : List ℕ) (j : ℕ) : l.getD j 0 ≤ l.foldl max 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[j]? with
  | none => simp
  | some v => exact le_foldl_max_of_mem (List.mem_of_getElem? h)

theorem size_foldl_max_le (l : List ℕ) : (l.foldl max 0).size ≤ (encList encNat l).length := by
  have mem : l.foldl max 0 ∈ 0 :: l := List.max_mem (List.cons_ne_nil _ _)
  rcases List.mem_cons.mp mem with h | h
  · simp [h]
  · simpa only [length_encNat_eq_size] using length_le_encList_of_mem encNat h

theorem listMax_binary {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).foldl max 0) encIn encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encProd encNat encNat) encNat :=
    binary_max' (fst encNat encNat) (snd encNat encNat)
  exact (foldl_spec (step := fun (acc : ℕ) (a : ℕ) => max acc a) hl (const 0) hstep
    (fun z _ acc => acc ≤ (l z).foldl max 0)
    (fun _ => Nat.zero_le _)
    (fun z consumed acc a hpref hle => by
      have hmem : a ∈ l z := by
        obtain ⟨t, ht⟩ := hpref
        rw [← ht]
        simp
      exact max_le hle (le_foldl_max_of_mem hmem))
    (size := fun z => (encList encNat (l z)).length)
    hl.polyBounded_length
    (fun z _ acc _ hle => by
      rw [length_encNat_eq_size]
      have h1 : acc.size ≤ ((l z).foldl max 0).size := Nat.size_le_size hle
      have h2 := size_foldl_max_le (l z)
      omega)).1

theorem listRange_unary {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (n x)) encIn (encList encNat) := by
  have hstep : ComputableInPolyTime
      (fun p : Unit × (ℕ × List ℕ) => (p.2.1 + 1, p.2.2 ++ [p.2.1]))
      (encProd encUnit (encProd encUnary (encList encNat)))
      (encProd encUnary (encList encNat)) := by
    poly_fields ⟨_, hk, hl⟩ from encProd encUnit (encProd encUnary (encList encNat))
    exact (unary_add' hk (const 1)).prod
      (append' hl (cons' (unary_to_binary.comp hk) (const [])))
  have hinit : ComputableInPolyTime (fun _ : γ => (0, ([] : List ℕ)))
      encIn (encProd encUnary (encList encNat)) := const (0, [])
  have hiter := (iterateWith_spec
    (step := fun (_ : Unit) (st : ℕ × List ℕ) => (st.1 + 1, st.2 ++ [st.1]))
    (const ()) hn hinit hstep
    (fun _ s st => st = (s, List.range s))
    (fun _ => rfl)
    (fun _ s st _ hst => by
      subst hst
      simp [List.range_succ])
    (size := fun x => 2 * n x + (n x * (2 * n x + 1)) + 4)
    (by
      have hnPB := hn.polyBounded
      exact ((((PolyBounded.const 2).mul hnPB).add
        (hnPB.mul (((PolyBounded.const 2).mul hnPB).add (PolyBounded.const 1)))).add
        (PolyBounded.const 4)))
    (fun x s st hs hst => by
      subst hst
      have hl := length_encList_le_of_forall encNat (List.range s) (n x) (fun a ha => by
        rw [length_encNat_eq_size]
        have haLt : a < s := List.mem_range.1 ha
        have h1 : a.size ≤ a := Nat.size_le.2 Nat.lt_two_pow_self
        omega)
      simp only [List.length_range] at hl
      have hmul : s * (2 * n x + 1) ≤ n x * (2 * n x + 1) := Nat.mul_le_mul_right _ hs
      enc_len)).1
  have hres := snd' hiter
  refine hres.of_enc_eq fun x => ?_
  apply congrArg (encList encNat)
  have heq : ∀ s, ((fun st : ℕ × List ℕ => (st.1 + 1, st.2 ++ [st.1]))^[s] (0, [])) =
      (s, List.range s) := by
    intro s
    induction s with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, List.range_succ]
  exact (congrArg Prod.snd (heq (n x))).symm

theorem listMem_binary {a : γ → ℕ} {l : γ → List ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => decide (a x ∈ l x)) encIn encBool := by
  have hany := anyWithInput (test := fun x y => a x == y) hl
    (binary_beq' (ha.comp (fst encIn encNat)) (snd encIn encNat))
  refine hany.of_enc_eq fun x => ?_
  apply congrArg encBool
  by_cases h : a x ∈ l x
  · simp only [h, decide_true, Bool.true_eq, List.any_eq_true, beq_iff_eq]
    exact ⟨a x, h, rfl⟩
  · simp only [h, decide_false, Bool.false_eq, List.any_eq_false, beq_iff_eq]
    intro y hy heq
    exact h (heq ▸ hy)

end BasicHelpers

/-! ### Section 1: Unconditional polynomial-time `Dag.argDesc` -/

section ArgDesc

/-- Iterative state for `dagBalArg`: either still halving `(lo, len, i, gOff)`, finished at a leaf
with `.inl res`, or jumped to `op` with `.inr (i', gOff')`. -/
private abbrev BalArgState := (ℕ × ℕ × ℕ × ℕ) ⊕ (Option (ℕ × ℕ) ⊕ (ℕ × ℕ))

private def eBalArgState : BalArgState ↪ List Bool :=
  encSum (encProd encNat (encProd encNat (encProd encNat encNat)))
    (encSum (encOption (encProd encNat encNat)) (encProd encNat encNat))

private def balArgStep (par : AugFamily × ℕ × ℕ) (st : BalArgState) : BalArgState :=
  let fam := par.1
  let sop := par.2.1
  let aop := par.2.2
  match st with
  | .inr done => .inr done
  | .inl (lo, len, i, gOff) =>
    if len ≤ 1 then
      .inr (.inl (((argSlots (DagCodeFamily.member fam lo).1)[i]?).map (dagSlotShift gOff)))
    else
      let h := len / 2
      let aL := dagBalArity aop fam lo h
      let aR := dagBalArity aop fam (lo + h) (len - h)
      let sL := dagBalSize sop fam lo h
      let sR := dagBalSize sop fam (lo + h) (len - h)
      if i < aL + aR then
        if i < aL then .inl (lo, h, i, gOff)
        else .inl (lo + h, len - h, i - aL, gOff + sL)
      else
        .inr (.inr (i - (aL + aR), gOff + (sL + sR)))

private def balArgRun (fam : AugFamily) (sop aop fuel lo len i gOff : ℕ) :
    Option (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  match (balArgStep (fam, sop, aop))^[fuel] (.inl (lo, len, i, gOff)) with
  | .inl _ => .inl none
  | .inr done => done

private theorem balArgStep_inr (par : AugFamily × ℕ × ℕ) (d : Option (ℕ × ℕ) ⊕ (ℕ × ℕ)) :
    ∀ fuel, (balArgStep par)^[fuel] (.inr d) = .inr d
  | 0 => rfl
  | fuel + 1 => by rw [Function.iterate_succ_apply, balArgStep, balArgStep_inr par d fuel]

private theorem dagSlotShift_comp (m n : ℕ) :
    dagSlotShift m ∘ dagSlotShift n = dagSlotShift (m + n) := by
  funext p
  rcases p with ⟨g, a⟩
  simp only [Function.comp_apply, dagSlotShift_apply, Nat.add_assoc, Nat.add_comm n m]

private theorem balArgRun_eq (fam : AugFamily) (sop aop : ℕ) (opArg : ℕ → Option (ℕ × ℕ)) :
    ∀ fuel lo len i gOff,
      (dagBalArg fam sop aop opArg fuel lo len i).map (dagSlotShift gOff) =
        match balArgRun fam sop aop fuel lo len i gOff with
        | .inl res => res
        | .inr (i', gOff') => (opArg i').map (dagSlotShift gOff')
  | 0, lo, len, i, gOff => by
    simp [dagBalArg, balArgRun]
  | fuel + 1, lo, len, i, gOff => by
    rw [dagBalArg, balArgRun, Function.iterate_succ_apply, balArgStep]
    simp only [dagSlotCat, dagCat]
    split_ifs with hlen htot hL
    · rw [balArgStep_inr]
    · have ih := balArgRun_eq fam sop aop opArg fuel lo (len / 2) i gOff
      simpa [balArgRun] using ih
    · have ih := balArgRun_eq fam sop aop opArg fuel (lo + len / 2) (len - len / 2)
        (i - dagBalArity aop fam lo (len / 2)) (gOff + dagBalSize sop fam lo (len / 2))
      rw [Option.map_map, dagSlotShift_comp]
      simpa [balArgRun] using ih
    · rw [balArgStep_inr, Option.map_map, dagSlotShift_comp]

private theorem balArgStep_polyTime :
    ComputableInPolyTime (fun q : (AugFamily × ℕ × ℕ) × BalArgState => balArgStep q.1 q.2)
      (encProd (encProd eAugFamily (encProd encNat encNat)) eBalArgState) eBalArgState := by
  let encPar := encProd eAugFamily (encProd encNat encNat)
  let encQ := encProd encPar eBalArgState
  let encL := encProd encNat (encProd encNat (encProd encNat encNat))
  let encR := encSum (encOption (encProd encNat encNat)) (encProd encNat encNat)
  have hres := sumElimPair (snd encPar eBalArgState)
    (by
      let enc1 := encProd encQ encL
      poly_fields ⟨⟨⟨hfam, hsop, haop⟩, _⟩, hlo, hlen, hi, hgOff⟩ from enc1
      have hleaf : ComputableInPolyTime
          (fun p : ((AugFamily × ℕ × ℕ) × BalArgState) × (ℕ × ℕ × ℕ × ℕ) =>
            let fam := p.1.1.1; let lo := p.2.1; let i := p.2.2.2.1; let gOff := p.2.2.2.2
            (Sum.inr (Sum.inl (((argSlots (DagCodeFamily.member fam lo).1)[i]?).map
              (dagSlotShift gOff))) : BalArgState)) enc1 eBalArgState := by
        have hmap := shiftedSlot_polyTime (augFamily_memberCode_polyTime hfam hlo) hi hgOff
        exact (sumInr encL encR).comp ((sumInl (encOption (encProd encNat encNat))
          (encProd encNat encNat)).comp hmap)
      have hh := binary_div' hlen (const 2)
      have hloR := binary_add' hlo hh
      have hlenR := binary_sub' hlen hh
      have haL := dagBalArity_polyTime haop hfam hlo hh
      have haR := dagBalArity_polyTime haop hfam hloR hlenR
      have hsL := dagBalSize_polyTime hsop hfam hlo hh
      have hsR := dagBalSize_polyTime hsop hfam hloR hlenR
      have haTot := binary_add' haL haR
      have hsTot := binary_add' hsL hsR
      have hbrL := (sumInl encL encR).comp (hlo.prod (hh.prod (hi.prod hgOff)))
      have hbrR := (sumInl encL encR).comp
        (hloR.prod (hlenR.prod ((binary_sub' hi haL).prod (binary_add' hgOff hsL))))
      have hbrOp := (sumInr encL encR).comp
        ((sumInr (encOption (encProd encNat encNat)) (encProd encNat encNat)).comp
          ((binary_sub' hi haTot).prod (binary_add' hgOff hsTot)))
      exact ite_decide (binary_le' hlen (const 1)) hleaf
        (ite_decide (binary_lt' hi haTot)
          (ite_decide (binary_lt' hi haL) hbrL hbrR) hbrOp))
    ((sumInr encL encR).comp (snd encQ encR))
  refine hres.of_enc_eq fun q => ?_
  apply congrArg eBalArgState
  rcases q with ⟨⟨fam, sop, aop⟩, st⟩
  cases st with
  | inl x => rcases x with ⟨lo, len, i, gOff⟩; rfl
  | inr d => rfl

private theorem size_dagBalSize_le (sop : ℕ) (fam : AugFamily) (lo len : ℕ) :
    (dagBalSize sop fam lo len).size ≤
      (lo + len).size + len.size + sop.size + (eAugFamily fam).length + 25 := by
  unfold dagBalSize
  have hfam := size_memberSizeSum_le fam (lo + len)
  have hsub := Nat.size_le_size (Nat.sub_le (memberSizeSum fam (lo + len)) (memberSizeSum fam lo))
  have hlen := Nat.size_le_size (Nat.sub_le len 1)
  have hmul := size_mul_le (len - 1) sop
  have hadd := size_add_le_max (memberSizeSum fam (lo + len) - memberSizeSum fam lo)
    ((len - 1) * sop)
  omega

private theorem size_memberCode_len_le (fam : AugFamily) (t : ℕ) :
    (DagCodeFamily.member fam t).1.length ≤ (eAugFamily fam).length * 20 + 20 ∧
    (DagCodeFamily.member fam t).2.length ≤ 2 := by
  change (fam.memberCode t).1.length ≤ _ ∧ (fam.memberCode t).2.length ≤ 2
  cases fam with
  | broadcastSources count kf width =>
    simp [AugFamily.memberCode, PairSweep.DescriptorRelocation.BroadcastNative.sourcePair]
  | broadcastLinks count kf width =>
    have hkfl : kf ≤ (eAugFamily (.broadcastLinks count kf width)).length := by
      enc_len [eAugFamily_apply, eAugFamily_toSum]
    simp only [AugFamily.memberCode]
    split_ifs
    · simp
    · simp only [AugFamily.length_equalityTail_gates, List.length_singleton]; omega
  | adjacentRow n' a w =>
    have hawl : a + w ≤ (eAugFamily (.adjacentRow n' a w)).length := by
      enc_len [eAugFamily_apply, eAugFamily_toSum]
    simp only [AugFamily.memberCode, AugFamily.length_row_gates, List.length_singleton]
    split_ifs <;> omega

private theorem mem_argSlots_lt :
    ∀ {xs : List (Circuits.Boolean.Op × List ℕ)} {g a : ℕ}, (g, a) ∈ argSlots xs →
      g < xs.length ∧ a < dagArity xs
  | [], _, _, h => by simp [argSlots] at h
  | x :: xs, g, a, h => by
    rw [argSlots, List.mem_append] at h
    rcases h with h1 | h2
    · simp only [List.mem_map, List.mem_range] at h1
      obtain ⟨j, hj, hpair⟩ := h1
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      simp only [List.length_cons, dagArity, List.map_cons, List.sum_cons]
      omega
    · simp only [List.mem_map] at h2
      obtain ⟨⟨g', a'⟩, hmem, hpair⟩ := h2
      simp only [Prod.map_apply, Nat.succ_eq_add_one, id_eq, Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      have ih := mem_argSlots_lt hmem
      simp only [List.length_cons, dagArity, List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem dagArity_memberCode_le (fam : AugFamily) (t : ℕ) :
    dagArity (DagCodeFamily.member fam t).1 ≤ (eAugFamily fam).length * 20 + 20 := by
  change dagArity (fam.memberCode t).1 ≤ _
  cases fam with
  | broadcastSources count kf width =>
    simp [AugFamily.memberCode,
      PairSweep.DescriptorRelocation.BroadcastNative.sourcePair, dagArity]
  | broadcastLinks count kf width =>
    have hkfl : kf ≤ (eAugFamily (.broadcastLinks count kf width)).length := by
      enc_len [eAugFamily_apply, eAugFamily_toSum]
    simp only [AugFamily.memberCode]
    split_ifs
    · simp [dagArity]
    · simp only [AugFamily.dagArity_equalityTail_gates]; omega
  | adjacentRow n' a' w' =>
    have hawl : a' + w' ≤ (eAugFamily (.adjacentRow n' a' w')).length := by
      enc_len [eAugFamily_apply, eAugFamily_toSum]
    simp only [AugFamily.memberCode, AugFamily.dagArity_row_gates]
    split_ifs <;> omega

private theorem member_argSlot_size {fam : AugFamily} {t g a : ℕ}
    (h : (g, a) ∈ argSlots (DagCodeFamily.member fam t).1) :
    g.size ≤ (eAugFamily fam).length + 10 ∧ a.size ≤ (eAugFamily fam).length + 10 := by
  have bound {j : ℕ} (hj : j ≤ (eAugFamily fam).length * 20 + 20) :
      j.size ≤ (eAugFamily fam).length + 10 := by
    have := (Nat.size_le_size hj).trans (size_add_le_max _ 20)
    have := size_mul_le (eAugFamily fam).length 20
    have := Nat.size_le_self (eAugFamily fam).length
    have : (20 : ℕ).size = 5 := by decide
    omega
  obtain ⟨hg, ha⟩ := mem_argSlots_lt h
  exact ⟨bound (hg.le.trans (size_memberCode_len_le fam t).1),
    bound (ha.le.trans (dagArity_memberCode_le fam t))⟩

-- Both descents return a possibly absent gate and argument index.
private def argResultBound (G A : ℕ) : Option (ℕ × ℕ) → Prop
  | none => True
  | some (g, a) => g.size ≤ G ∧ a.size ≤ A

private theorem argResultBound.mono {G A G' A' : ℕ} {res : Option (ℕ × ℕ)}
    (h : argResultBound G A res) (hg : G ≤ G') (ha : A ≤ A') : argResultBound G' A' res := by
  cases res with
  | none => trivial
  | some _ => exact ⟨h.1.trans hg, h.2.trans ha⟩

private theorem argResultBound.shifted {G A : ℕ} (xs : List (ℕ × ℕ)) (j off : ℕ)
    (hoff : off.size < G) (mem : ∀ g a, (g, a) ∈ xs → g.size < G ∧ a.size ≤ A) :
    argResultBound G A ((xs[j]?).map (dagSlotShift off)) := by
  cases hslot : xs[j]? with
  | none => trivial
  | some ga =>
    rcases ga with ⟨g, a⟩
    simp only [Option.map_some, dagSlotShift_apply, argResultBound]
    obtain ⟨hg, ha⟩ := mem g a (List.mem_of_getElem? hslot)
    exact ⟨(size_add_le_max g off).trans (max_lt hg hoff), ha⟩

-- One invariant controls the encoding during the loop and the size of its
-- final result. Only the accumulated gate offset can grow between steps.
private def balArgBound (fam : AugFamily) (sop lo len i gOff s : ℕ) (st : BalArgState) : Prop :=
  let delta := (lo + len).size + len.size + sop.size + (eAugFamily fam).length + 30
  match st with
  | .inl (lo', len', i', gOff') =>
    lo' + len' ≤ lo + len ∧ len' ≤ len ∧ i' ≤ i ∧ gOff'.size ≤ gOff.size + s * delta
  | .inr (.inl res) => argResultBound (gOff.size + s * delta + (eAugFamily fam).length + 10)
      ((eAugFamily fam).length + 10) res
  | .inr (.inr (i', gOff')) =>
    i' ≤ i ∧ gOff'.size ≤ gOff.size + s * delta

private theorem balArgBound.step {fam : AugFamily} {sop lo len i gOff s : ℕ}
    {st : BalArgState} (aop : ℕ) (h : balArgBound fam sop lo len i gOff s st) :
    balArgBound fam sop lo len i gOff (s + 1) (balArgStep (fam, sop, aop) st) := by
  dsimp only [balArgBound] at h ⊢
  set D0 := (lo + len).size + len.size + sop.size + (eAugFamily fam).length + 30
  have hmul : (s + 1) * D0 = s * D0 + D0 := Nat.succ_mul s D0
  cases st with
  | inr d =>
    cases d with
    | inl res => exact argResultBound.mono h (by omega) le_rfl
    | inr ig =>
      simp only [balArgStep]
      exact ⟨h.1, by omega⟩
  | inl q =>
    rcases q with ⟨lo', len', i', gOff'⟩
    obtain ⟨hll, hlen', hi', hg'⟩ := h
    dsimp only [balArgStep]
    split_ifs with h1 h2 h3
    · refine argResultBound.shifted _ i' gOff' (by omega) ?_
      intro g a ha
      have := member_argSlot_size ha
      omega
    · exact ⟨by omega, by omega, hi', by omega⟩
    · have hsL := size_dagBalSize_le sop fam lo' (len' / 2)
      have hadd := size_add_le_max gOff' (dagBalSize sop fam lo' (len' / 2))
      have hll1 : (lo' + len' / 2).size ≤ (lo + len).size := Nat.size_le_size (by omega)
      have hll2 : (len' / 2).size ≤ len.size := Nat.size_le_size (by omega)
      exact ⟨by omega, by omega, by omega, by omega⟩
    · have hsL := size_dagBalSize_le sop fam lo' (len' / 2)
      have hsR := size_dagBalSize_le sop fam (lo' + len' / 2) (len' - len' / 2)
      have hadd1 := size_add_le_max (dagBalSize sop fam lo' (len' / 2))
        (dagBalSize sop fam (lo' + len' / 2) (len' - len' / 2))
      have hadd2 := size_add_le_max gOff'
        (dagBalSize sop fam lo' (len' / 2) +
          dagBalSize sop fam (lo' + len' / 2) (len' - len' / 2))
      have hll1 : (lo' + len' / 2).size ≤ (lo + len).size := Nat.size_le_size (by omega)
      have hll2 : (len' / 2).size ≤ len.size := Nat.size_le_size (by omega)
      have hll3 : (lo' + len' / 2 + (len' - len' / 2)).size ≤ (lo + len).size :=
        Nat.size_le_size (by omega)
      have hll4 : (len' - len' / 2).size ≤ len.size := Nat.size_le_size (by omega)
      exact ⟨by omega, by omega⟩

private theorem balArgRun_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {fam : γ → AugFamily} {sop aop fuel lo len i gOff : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hsop : ComputableInPolyTime sop encIn encNat)
    (haop : ComputableInPolyTime aop encIn encNat)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hlen : ComputableInPolyTime len encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat)
    (hgOff : ComputableInPolyTime gOff encIn encNat) :
    ComputableInPolyTime
      (fun x => balArgRun (fam x) (sop x) (aop x) (fuel x) (lo x) (len x) (i x) (gOff x))
      encIn (encSum (encOption (encProd encNat encNat)) (encProd encNat encNat)) := by
  let encL := encProd encNat (encProd encNat (encProd encNat encNat))
  let encR := encSum (encOption (encProd encNat encNat)) (encProd encNat encNat)
  have hinit : ComputableInPolyTime
      (fun x => (Sum.inl (lo x, len x, i x, gOff x) : BalArgState)) encIn eBalArgState :=
    (sumInl encL encR).comp (hlo.prod (hlen.prod (hi.prod hgOff)))
  let delta : γ → ℕ := fun x =>
    (lo x + len x).size + (len x).size + (sop x).size + (eAugFamily (fam x)).length + 30
  have hiter := (iterateWith_spec (step := balArgStep)
    (hfam.prod (hsop.prod haop)) hfuel hinit balArgStep_polyTime
    (fun x => balArgBound (fam x) (sop x) (lo x) (len x) (i x) (gOff x))
    (fun x => ⟨le_rfl, le_rfl, le_rfl, by simp⟩)
    (fun x _ _ _ h => h.step (aop x))
    (size := fun x =>
      let B := (lo x + len x).size + (i x).size + (gOff x).size +
        fuel x * delta x + (eAugFamily (fam x)).length + 30
      16 * B + 20)
    (by
      have hfuelPB := hfuel.polyBounded
      have hllPB := (binary_size.comp (binary_add' hlo hlen)).polyBounded
      have hlenPB := (binary_size.comp hlen).polyBounded
      have hsopPB := (binary_size.comp hsop).polyBounded
      have hiPB := (binary_size.comp hi).polyBounded
      have hgPB := (binary_size.comp hgOff).polyBounded
      have hfamPB := hfam.polyBounded_length
      have hdelPB : PolyBounded (fun x => (encIn x).length) delta :=
        (((hllPB.add hlenPB).add hsopPB).add hfamPB).add (PolyBounded.const 30)
      have hBPB := ((((hllPB.add hiPB).add hgPB).add (hfuelPB.mul hdelPB)).add hfamPB).add
        (PolyBounded.const 30)
      exact ((PolyBounded.const 16).mul hBPB).add (PolyBounded.const 20))
    (fun x s st hs hok => by
      dsimp only [balArgBound] at hok
      have hsd : s * delta x ≤ fuel x * delta x := Nat.mul_le_mul_right _ hs
      dsimp only [delta] at hsd ⊢
      cases st with
      | inl q =>
        rcases q with ⟨lo', len', i', gOff'⟩
        obtain ⟨hll, _, hi', hg'⟩ := hok
        have hlos : lo'.size ≤ (lo x + len x).size := Nat.size_le_size (by omega)
        have hlens : len'.size ≤ (lo x + len x).size := Nat.size_le_size (by omega)
        have his : i'.size ≤ (i x).size := Nat.size_le_size hi'
        enc_len [eBalArgState, length_encNat_eq_size]
      | inr d =>
        cases d with
        | inl res =>
          cases res with
          | none =>
            enc_len [eBalArgState, encOption_none]
          | some ga =>
            rcases ga with ⟨g, a⟩
            dsimp only [argResultBound] at hok
            enc_len [eBalArgState, encOption_some, length_encNat_eq_size]
        | inr ig =>
          rcases ig with ⟨i', gOff'⟩
          have his : i'.size ≤ (i x).size := Nat.size_le_size hok.1
          enc_len [eBalArgState, length_encNat_eq_size])).1
  have hfin := sumElimPair hiter
    (const (encOut := encR) (.inl none))
    (snd encIn encR)
  refine hfin.of_enc_eq fun x => ?_
  apply congrArg encR
  unfold balArgRun
  cases (balArgStep (fam x, sop x, aop x))^[fuel x] (.inl (lo x, len x, i x, gOff x)) <;> rfl

/-- Iterative state for `Dag.argDesc`: active `(i, k, gOff)` or finished `Option (ℕ × ℕ)`. -/
private abbrev ArgState := (ℕ × ℕ × ℕ) ⊕ Option (ℕ × ℕ)

private def eArgState : ArgState ↪ List Bool :=
  encSum (encProd encUnary (encProd encNat encNat)) (encOption (encProd encNat encNat))

private def argDescStep (par : AugDag × DagCache) (st : ArgState) : ArgState :=
  let D := par.1
  let K := par.2
  match st with
  | .inr res => .inr res
  | .inl (i, k, gOff) =>
    match D.nodes[i]? with
    | none => .inr none
    | some (.leaf _ cd) => .inr (((argSlots cd.1)[k]?).map (dagSlotShift gOff))
    | some (.gen _ fam t) =>
      .inr (((argSlots (DagCodeFamily.member fam t).1)[k]?).map (dagSlotShift gOff))
    | some (.comp _ d c) =>
      if k < K.arity c then .inl (c, k, gOff) else .inl (d, k - K.arity c, gOff + K.size c)
    | some (.append _ c d) =>
      if k < K.arity c then .inl (c, k, gOff) else .inl (d, k - K.arity c, gOff + K.size c)
    | some (.replicate _ m c) =>
      if 0 < K.arity c ∧ k / K.arity c < m then
        .inl (c, k % K.arity c, gOff + k / K.arity c * K.size c)
      else .inr none
    | some (.parallel _ _ a b) =>
      if k < K.arity a then .inl (a, k, gOff) else .inl (b, k - K.arity a, gOff + K.size a)
    | some (.wire ..) => .inr none
    | some (.subst ..) => .inr none
    | some (.pi _ m fam) =>
      if k < memberAritySum fam m then
        let t := dagLocate (memberAritySum fam) m k
        .inr (((argSlots (DagCodeFamily.member fam t).1)[k - memberAritySum fam t]?).map
          (dagSlotShift (gOff + memberSizeSum fam t)))
      else .inr none
    | some (.balanced _ op unit m fam) =>
      if m = 0 then .inl (unit, k, gOff)
      else
        match balArgRun fam (K.size op) (K.arity op) (dagBalFuel m) 0 m k gOff with
        | .inl res => .inr res
        | .inr (k', gOff') => .inl (op, k', gOff')
    | some (.propagate count) =>
      if k < 4 * count then
        let j := k / 4
        let r := k % 4
        .inr (some (gOff + (2 * j + 1 + r / 2), r % 2))
      else .inr none

private theorem argDescStep_inr (par : AugDag × DagCache) (res : Option (ℕ × ℕ)) :
    ∀ fuel, (argDescStep par)^[fuel] (.inr res) = .inr res
  | 0 => rfl
  | fuel + 1 => by rw [Function.iterate_succ_apply, argDescStep, argDescStep_inr par res fuel]

private def argStateExtract : ArgState → Option (ℕ × ℕ)
  | .inl _ => none
  | .inr res => res

private theorem argDesc_eq_iterate (D : AugDag) (K : DagCache) :
    ∀ fuel i k gOff,
      (D.argDesc K fuel i k).map (dagSlotShift gOff) =
        argStateExtract ((argDescStep (D, K))^[fuel] (.inl (i, k, gOff)))
  | 0, _, _, _ => rfl
  | fuel + 1, i, k, gOff => by
    rw [Dag.argDesc, Function.iterate_succ_apply, argDescStep]
    dsimp only
    cases hx : D.nodes[i]? with
    | none => simp [argDescStep_inr, argStateExtract]
    | some nd =>
      cases nd with
      | leaf | gen | wire | subst => simp [argDescStep_inr, argStateExtract]
      | comp _ d c | append _ c d | parallel _ _ c d =>
        simp only [dagSlotCat, dagCat]
        split_ifs
        · exact argDesc_eq_iterate D K fuel c k gOff
        · rw [Option.map_map, dagSlotShift_comp]
          exact argDesc_eq_iterate D K fuel d (k - K.arity c) (gOff + K.size c)
      | replicate _ m c =>
        dsimp only
        split_ifs
        · rw [Option.map_map, dagSlotShift_comp]
          exact argDesc_eq_iterate D K fuel c (k % K.arity c) (gOff + k / K.arity c * K.size c)
        · simp [argDescStep_inr, argStateExtract]
      | pi _ m fam =>
        dsimp only
        rw [argAt_eq_locate]
        split_ifs with h
        · rw [argDescStep_inr, Option.map_map, dagSlotShift_comp]; rfl
        · simp [argDescStep_inr, argStateExtract]
      | balanced _ op unit m fam =>
        dsimp only
        split_ifs with hm
        · exact argDesc_eq_iterate D K fuel unit k gOff
        · rw [balArgRun_eq]
          cases hbal : balArgRun fam (K.size op) (K.arity op) (dagBalFuel m) 0 m k gOff with
          | inl res => rw [argDescStep_inr]; rfl
          | inr kg =>
            rcases kg with ⟨k', gOff'⟩
            exact argDesc_eq_iterate D K fuel op k' gOff'
      | propagate count =>
        dsimp only
        split_ifs with h
        · simp [argDescStep_inr, argStateExtract, dagSlotShift_apply, Nat.add_comm]
        · simp [argDescStep_inr, argStateExtract]

-- Composition, append and parallel composition all concatenate argument lists.
private theorem argConcat_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {K : γ → DagCache} {c d k off : γ → ℕ}
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hc : ComputableInPolyTime c encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat) (hoff : ComputableInPolyTime off encIn encNat) :
    ComputableInPolyTime (fun x =>
      if k x < (K x).arity (c x) then .inl (c x, k x, off x)
      else .inl (d x, k x - (K x).arity (c x), off x + (K x).size (c x))) encIn eArgState := by
  have hac := dagCache_arity_polyTime hK hc
  have hsc := dagCache_size_polyTime hK hc
  have push := sumInl (encProd encUnary (encProd encNat encNat))
    (encOption (encProd encNat encNat))
  exact ite_decide (binary_lt' hk hac) (push.comp (hc.prod (hk.prod hoff)))
    (push.comp (hd.prod ((binary_sub' hk hac).prod (binary_add' hoff hsc))))

private theorem argDescStep_polyTime :
    ComputableInPolyTime (fun q : (AugDag × DagCache) × ArgState => argDescStep q.1 q.2)
      (encProd (encProd eAugDag eDagCache) eArgState) eArgState := by
  let encPar := encProd eAugDag eDagCache
  let encQ := encProd encPar eArgState
  let encL := encProd encUnary (encProd encNat encNat)
  let encR := encOption (encProd encNat encNat)
  have hres := sumElimPair (snd encPar eArgState)
    (by
      let enc1 := encProd encQ encL
      poly_fields ⟨⟨⟨hD, hK⟩, _⟩, hi, hk, hgOff⟩ from enc1
      have hns := augDag_nodes_polyTime hD
      have hget := ComputableInPolyTime.getElem? (encA := eAugNode) hns hi
      exact optionElimPair hget (const (encOut := eArgState) (.inr none))
        ((eAugNodeData_elim_polyTime
          -- leaf
          (by
            let encB := encProd enc1 (encProd encNat encCode)
            poly_fields ⟨hp, _, hcd⟩ from encB
            exact (sumInr encL encR).comp
              (shiftedSlot_polyTime hcd (hk.comp hp) (hgOff.comp hp)))
          -- gen
          (by
            let encB := encProd enc1 (encProd encNat (encProd eAugFamily encNat))
            poly_fields ⟨hp, _, hfam, ht⟩ from encB
            exact (sumInr encL encR).comp (shiftedSlot_polyTime
              (augFamily_memberCode_polyTime hfam ht) (hk.comp hp) (hgOff.comp hp)))
          -- comp
          (by
            let encB := encProd enc1 (encProd encNat (encProd encUnary encUnary))
            poly_fields ⟨hp, _, hd, hc⟩ from encB
            exact argConcat_polyTime (hK.comp hp) hc hd (hk.comp hp) (hgOff.comp hp))
          -- append
          (by
            let encB := encProd enc1 (encProd encNat (encProd encUnary encUnary))
            poly_fields ⟨hp, _, hc, hd⟩ from encB
            exact argConcat_polyTime (hK.comp hp) hc hd (hk.comp hp) (hgOff.comp hp))
          -- replicate
          (by
            let encB := encProd enc1 (encProd encNat (encProd encNat encUnary))
            poly_fields ⟨hp, _, hm, hc⟩ from encB
            have hK' := hK.comp hp; have hk' := hk.comp hp; have hg' := hgOff.comp hp
            have hac := dagCache_arity_polyTime hK' hc
            have hsc := dagCache_size_polyTime hK' hc
            have hq := binary_div' hk' hac
            have hr := binary_mod' hk' hac
            exact (bool_and' (binary_lt' (const 0) hac) (binary_lt' hq hm)).ite
              ((sumInl encL encR).comp
                (hc.prod (hr.prod (binary_add' hg' (binary_mul' hq hsc)))))
              (const (encOut := eArgState) (.inr none)))
          -- parallel
          (by
            let encB := encProd enc1 (encProd encNat (encProd encNat (encProd encUnary encUnary)))
            poly_fields ⟨hp, _, _, ha', hb'⟩ from encB
            exact argConcat_polyTime (hK.comp hp) ha' hb' (hk.comp hp) (hgOff.comp hp))
          -- wire
          (const (encOut := eArgState) (.inr none))
          -- subst
          (const (encOut := eArgState) (.inr none))
          -- pi
          (by
            let encB := encProd enc1 (encProd encNat (encProd encNat eAugFamily))
            poly_fields ⟨hp, _, hm, hfam⟩ from encB
            have hk' := hk.comp hp; have hg' := hgOff.comp hp
            have htot := augFamily_aritySum_polyTime hfam hm
            have ht := dagLocate_polyTime hfam hm hk'
              (augFamily_aritySum_polyTime (fst eAugFamily encNat) (snd eAugFamily encNat))
            have hmem := augFamily_memberCode_polyTime hfam ht
            have haOff := augFamily_aritySum_polyTime hfam ht
            have hsOff := augFamily_sizeSum_polyTime hfam ht
            have hmap := shiftedSlot_polyTime hmem (binary_sub' hk' haOff) (binary_add' hg' hsOff)
            exact ite_decide (binary_lt' hk' htot)
              ((sumInr encL encR).comp hmap)
              (const (encOut := eArgState) (.inr none)))
          -- balanced
          (by
            let encB := encProd enc1
              (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat eAugFamily))))
            poly_fields ⟨hp, _, hop, hunit, hm, hfam⟩ from encB
            have hK' := hK.comp hp; have hk' := hk.comp hp; have hg' := hgOff.comp hp
            have hsop := dagCache_size_polyTime hK' hop
            have haop := dagCache_arity_polyTime hK' hop
            have hbal := balArgRun_polyTime hfam hsop haop (dagBalFuel_polyTime hm)
              (const 0) hm hk' hg'
            have hbalRes := sumElimPair hbal
              ((sumInr encL encR).comp (snd encB encR))
              ((sumInl encL encR).comp
                ((hop.comp (fst encB (encProd encNat encNat))).prod
                  (snd encB (encProd encNat encNat))))
            exact ite_decide (binary_eq' hm (const 0))
              ((sumInl encL encR).comp (hunit.prod (hk'.prod hg')))
              hbalRes)
          -- propagate
          (by
            let encB := encProd enc1 encNat
            poly_fields ⟨hp, hcnt⟩ from encB
            have hk' := hk.comp hp; have hg' := hgOff.comp hp
            have hj := binary_div' hk' (const 4)
            have hr := binary_mod' hk' (const 4)
            have hgVal := binary_add' hg'
              (binary_add' (binary_add' (binary_mul' (const 2) hj) (const 1))
                (binary_div' hr (const 2)))
            have haVal := binary_mod' hr (const 2)
            exact ite_decide (binary_lt' hk' (binary_mul' (const 4) hcnt))
              ((sumInr encL encR).comp ((optionSome (encProd encNat encNat)).comp
                (hgVal.prod haVal)))
              (const (encOut := eArgState) (.inr none)))).comp
          ((fst enc1 eAugNode).prod (augNodeToData_polyTime (snd enc1 eAugNode)))))
    ((sumInr encL encR).comp (snd encQ encR))
  refine hres.of_enc_eq fun q => ?_
  apply congrArg eArgState
  rcases q with ⟨⟨D, K⟩, st⟩
  cases st with
  | inr res => rfl
  | inl x =>
    rcases x with ⟨i, k, gOff⟩
    simp only [Function.comp_apply, argDescStep, Sum.elim_inl, Bool.and_eq_true,
      decide_eq_true_eq]
    cases h : D.nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | balanced _ op unit m fam =>
        simp only [Option.elim_some, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
          Sum.elim_inl, Sum.elim_inr]
        cases balArgRun fam (K.size op) (K.arity op) (dagBalFuel m) 0 m k gOff <;> rfl
      | _ => rfl

private theorem dagBalFuel_le_size_add_two (k : ℕ) : dagBalFuel k ≤ k.size + 2 := by
  apply Nat.add_le_add_right
  refine (Nat.log_le_clog 2 k).trans ?_
  rw [Nat.clog_le_iff_le_pow (by decide)]
  exact (Nat.lt_size_self k).le

private theorem size_getD_zero_le (l : List ℕ) (j : ℕ) :
    (l.getD j 0).size ≤ (encList encNat l).length :=
  (Nat.size_le_size (getD_zero_le_foldl_max l j)).trans (size_foldl_max_le l)

/-- Each node size fits in the encoding of the whole cache, even at a missing index. -/
theorem size_dagCache_size_le (K : DagCache) (j : ℕ) :
    (K.size j).size ≤ (eDagCache K).length := by
  refine (size_getD_zero_le K.sizes j).trans ?_
  enc_len [eDagCache_apply]

/-- Each output count fits in the encoding of the whole cache. -/
theorem size_dagCache_outputCount_le (K : DagCache) (j : ℕ) :
    (K.outputCount j).size ≤ (eDagCache K).length := by
  refine (size_getD_zero_le K.outputs j).trans ?_
  enc_len [eDagCache_apply]

/-- Each arity fits in the encoding of the whole cache. -/
theorem size_dagCache_arity_le (K : DagCache) (j : ℕ) :
    (K.arity j).size ≤ (eDagCache K).length := by
  refine (size_getD_zero_le K.arities j).trans ?_
  enc_len [eDagCache_apply]

private theorem balArgRun_size_le (fam : AugFamily) (sop aop : ℕ) :
    ∀ fuel lo len i gOff,
      match balArgRun fam sop aop fuel lo len i gOff with
      | .inl res => argResultBound (gOff.size + fuel * ((lo + len).size + len.size + sop.size +
          (eAugFamily fam).length + 30) + (eAugFamily fam).length + 10)
        ((eAugFamily fam).length + 10) res
      | .inr (i', gOff') =>
        i' ≤ i ∧ gOff'.size ≤ gOff.size + fuel * ((lo + len).size + len.size + sop.size +
          (eAugFamily fam).length + 30) := by
  intro fuel lo len i gOff
  have hinv (s : ℕ) : balArgBound fam sop lo len i gOff s
      ((balArgStep (fam, sop, aop))^[s] (.inl (lo, len, i, gOff))) := by
    induction s with
    | zero => exact ⟨le_rfl, le_rfl, le_rfl, by simp⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.step aop
  have h := hinv fuel
  unfold balArgRun
  cases hr : (balArgStep (fam, sop, aop))^[fuel] (.inl (lo, len, i, gOff)) with
  | inl _ => trivial
  | inr d => rw [hr] at h; cases d <;> exact h

/-- Unconditional polynomial-time computability of `Dag.argDesc`. -/
theorem argDesc_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {fuel i k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (D x).argDesc (K x) (fuel x) (i x) (k x))
      encIn (encOption (encProd encNat encNat)) := by
  let encL := encProd encUnary (encProd encNat encNat)
  let encR := encOption (encProd encNat encNat)
  have hinit : ComputableInPolyTime
      (fun x => (Sum.inl (i x, k x, 0) : ArgState)) encIn eArgState :=
    (sumInl encL encR).comp (hi.prod (hk.prod (const 0)))
  let N : γ → ℕ := fun x => (encList eAugNode (D x).nodes).length + (eDagCache (K x)).length + 30
  let stepB : γ → ℕ := fun x => (N x + 4) * (4 * N x + (k x).size + 40)
  have hiter := (iterateWith_spec (step := argDescStep)
    (hD.prod hK) hfuel hinit argDescStep_polyTime
    (fun x s st =>
      match st with
      | .inl (i', k', gOff') =>
        i' ≤ max (i x) (N x) ∧ k' ≤ k x ∧ gOff'.size ≤ s * stepB x
      | .inr res => argResultBound (s * stepB x + 2 * N x + (k x).size + 20) (2 * N x + 20) res)
    (fun _ => ⟨le_max_left _ _, le_rfl, by simp⟩)
    (fun x s st _ hok => by
      have hsbGe : 4 * N x + (k x).size + 40 ≤ stepB x :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      rw [Nat.succ_mul]
      cases st with
      | inr res => exact argResultBound.mono hok (by omega) le_rfl
      | inl q =>
        rcases q with ⟨i', k', gOff'⟩
        obtain ⟨hi', hk', hg'⟩ := hok
        dsimp only [argDescStep]
        cases hnd : (D x).nodes[i']? with
        | none => trivial
        | some nd =>
          have hfields := (payload_le_length_eAugNode _).trans
            (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd))
          have member (fam : AugFamily) (t : ℕ) (hf : (eAugFamily fam).length ≤ N x)
              (g a : ℕ) (h : (g, a) ∈ argSlots (DagCodeFamily.member fam t).1) :
              g.size < s * stepB x + stepB x + 2 * N x + (k x).size + 20 ∧
                a.size ≤ 2 * N x + 20 := by
            have := member_argSlot_size h
            omega
          have hg := hg'.trans (Nat.le_add_right _ (stepB x))
          cases nd with
          | leaf n cd =>
            dsimp only at hfields
            refine argResultBound.shifted (argSlots cd.1) k' gOff' (by omega) ?_
            intro g a ha
            have := mem_argSlots_lt ha
            have hcdL : (encCode cd).length ≤ N x := by dsimp only [N]; omega
            have := dagArity_le_encCode cd
            have := Nat.size_le_self g
            have := Nat.size_le_self a
            omega
          | gen n fam t =>
            dsimp only at hfields
            exact argResultBound.shifted _ k' gOff' (by omega)
              (member fam t (by dsimp only [N]; omega))
          | comp _ d c | append _ c d | parallel _ _ c d =>
            dsimp only at hfields
            have hdc : c ≤ N x ∧ d ≤ N x := by dsimp only [N]; omega
            dsimp only
            split_ifs
            · exact ⟨le_trans hdc.1 (le_max_right _ _), hk', hg⟩
            · have hsc := size_dagCache_size_le (K x) c
              have hadd := size_add_le_max gOff' ((K x).size c)
              dsimp only [N] at hsbGe ⊢
              exact ⟨le_trans hdc.2 (le_max_right _ _), by omega, by omega⟩
          | replicate n m c =>
            dsimp only at hfields
            have hc : c ≤ N x := by dsimp only [N]; omega
            dsimp only
            split_ifs with hrep
            · have hsc := size_dagCache_size_le (K x) c
              have hq : (k' / (K x).arity c).size ≤ (k x).size :=
                Nat.size_le_size ((Nat.div_le_self _ _).trans hk')
              have hqm := size_mul_le (k' / (K x).arity c) ((K x).size c)
              have hadd := size_add_le_max gOff' (k' / (K x).arity c * (K x).size c)
              have hmod : k' % (K x).arity c ≤ k x := (Nat.mod_le _ _).trans hk'
              dsimp only [N] at hsbGe ⊢
              exact ⟨le_trans hc (le_max_right _ _), hmod, by omega⟩
            · trivial
          | wire _ _ _ => trivial
          | subst _ _ _ => trivial
          | pi n m fam =>
            dsimp only at hfields
            dsimp only
            split_ifs with hpi
            · set t := dagLocate (memberAritySum fam) m k'
              have hfm : m.size + (eAugFamily fam).length ≤ N x := by dsimp only [N]; omega
              have htle : t ≤ m :=
                (Cslib.Algorithms.Lean.lowerBound_bounds _ 0 (m - 1)).2.trans
                  (max_le (Nat.zero_le _) (Nat.sub_le ..))
              have hts := Nat.size_le_size htle
              have hsz := size_memberSizeSum_le fam t
              have hoff := size_add_le_max gOff' (memberSizeSum fam t)
              exact argResultBound.shifted _ (k' - memberAritySum fam t)
                (gOff' + memberSizeSum fam t)
                (by omega) (member fam t (by omega))
            · trivial
          | balanced n op unit m fam =>
            dsimp only at hfields
            have hbalL : op + unit + m.size + (eAugFamily fam).length ≤ N x := by
              dsimp only [N]
              omega
            dsimp only
            split_ifs with hm0
            · exact ⟨le_trans (by omega) (le_max_right _ _), hk', hg⟩
            · have hb := balArgRun_size_le fam ((K x).size op) ((K x).arity op)
                (dagBalFuel m) 0 m k' gOff'
              have hbf := dagBalFuel_le_size_add_two m
              have hsop := size_dagCache_size_le (K x) op
              have hprod : dagBalFuel m * ((0 + m).size + m.size + ((K x).size op).size +
                  (eAugFamily fam).length + 30) ≤ stepB x := by
                simp only [Nat.zero_add]
                have h1 : dagBalFuel m ≤ N x + 4 := by omega
                have h2 : m.size + m.size + ((K x).size op).size + (eAugFamily fam).length + 30 ≤
                    4 * N x + (k x).size + 40 := by dsimp only [N] at hbalL ⊢; omega
                exact Nat.mul_le_mul h1 h2
              cases hr : balArgRun fam ((K x).size op) ((K x).arity op)
                  (dagBalFuel m) 0 m k' gOff' with
              | inl res =>
                rw [hr] at hb
                exact argResultBound.mono hb (by omega) (by omega)
              | inr ig =>
                rw [hr] at hb
                rcases ig with ⟨k'', gOff''⟩
                exact ⟨le_trans (by omega) (le_max_right _ _), hb.1.trans hk', by omega⟩
          | propagate count =>
            dsimp only
            split_ifs with hpr
            · have hidx : 2 * (k' / 4) + 1 + k' % 4 / 2 ≤ k x + 1 := by omega
              have hval := (Nat.size_le_size hidx).trans (size_add_le_max (k x) 1)
              rw [Nat.size_one] at hval
              have hadd := size_add_le_max gOff' (2 * (k' / 4) + 1 + k' % 4 / 2)
              have ha : (k' % 4 % 2).size ≤ 1 := Nat.size_le.2 (by omega)
              exact ⟨by omega, by omega⟩
            · trivial)
    (size := fun x =>
      let B := i x + N x + (k x).size + fuel x * stepB x + 40
      8 * B + 20)
    (by
      have hiPB := hi.polyBounded
      have hfuelPB := hfuel.polyBounded
      have hkPB := (binary_size.comp hk).polyBounded
      have hNPB : PolyBounded (fun x => (encIn x).length) N :=
        ((augDag_nodes_polyTime hD).polyBounded_length.add hK.polyBounded_length).add
          (PolyBounded.const 30)
      have hstepPB : PolyBounded (fun x => (encIn x).length) stepB :=
        (hNPB.add (PolyBounded.const 4)).mul
          ((((PolyBounded.const 4).mul hNPB).add hkPB).add (PolyBounded.const 40))
      have hBPB := (((hiPB.add hNPB).add hkPB).add (hfuelPB.mul hstepPB)).add
        (PolyBounded.const 40)
      exact ((PolyBounded.const 8).mul hBPB).add (PolyBounded.const 20))
    (fun x s st hs hok => by
      have hsm : s * stepB x ≤ fuel x * stepB x := Nat.mul_le_mul_right _ hs
      cases st with
      | inl q =>
        rcases q with ⟨i', k', gOff'⟩
        have hks : k'.size ≤ (k x).size := Nat.size_le_size hok.2.1
        enc_len [eArgState, length_encNat_eq_size]
      | inr res =>
        cases res with
        | none =>
          enc_len [eArgState, encOption_none]
        | some ga =>
          rcases ga with ⟨g, a⟩
          dsimp only [argResultBound] at hok
          enc_len [eArgState, encOption_some, length_encNat_eq_size])).1
  have hfin := sumElimPair hiter (const (encOut := encR) none) (snd encIn encR)
  refine hfin.of_enc_eq fun x => ?_
  apply congrArg encR
  have heq := argDesc_eq_iterate (D x) (K x) (fuel x) (i x) (k x) 0
  have hmap0 : ((D x).argDesc (K x) (fuel x) (i x) (k x)).map (dagSlotShift 0) =
      (D x).argDesc (K x) (fuel x) (i x) (k x) := by
    cases (D x).argDesc (K x) (fuel x) (i x) (k x) with
    | none => rfl
    | some p => rcases p with ⟨g, a⟩; simp [dagSlotShift_apply]
  rw [hmap0] at heq
  rw [heq]
  cases (argDescStep (D x, K x))^[fuel x] (.inl (i x, k x, 0)) <;> rfl

end ArgDesc

/-! ### Section 2: Unconditional polynomial-time `Dag.outSupportDesc` -/

section OutSupportDesc

private abbrev OutSupState := (ℕ × List ℕ) ⊕ ((ℕ × ℕ) × List ℕ)

private def eOutSupState : OutSupState ↪ List Bool :=
  encSum (encProd encUnary (encList encUnary)) (encProd (encProd encNat encNat) (encList encUnary))

private def outSupDescStep (par : (AugDag × DagCache) × ℕ) (st : OutSupState) : OutSupState :=
  let D := par.1.1
  let K := par.1.2
  let w := par.2
  match st with
  | .inr done => .inr done
  | .inl (i, stk) =>
    match D.nodes[i]? with
    | some (.subst n m ρ) =>
      let r :=
        if w = n then ρ.constSupport m false
        else if w = n + 1 then ρ.constSupport m true
        else (0, m)
      .inr (r, stk)
    | some (.comp n d c) =>
      match D.nodes[d]? with
      | some (.subst _ _ _) =>
        if w < n + K.size c then .inl (c, d :: stk)
        else .inr ((0, K.outputCount i), stk)
      | _ => .inr ((0, K.outputCount i), stk)
    | _ => .inr ((0, K.outputCount i), stk)

private def outSupUnwind (D : AugDag) (r : ℕ × ℕ) (stk : List ℕ) : ℕ × ℕ :=
  stk.foldl (fun acc d =>
    match D.nodes[d]? with
    | some (DagNode.subst _ m' ρ') => ρ'.inputImage m' acc.1 acc.2
    | _ => acc) r

private theorem outSupDescStep_inr (par : (AugDag × DagCache) × ℕ) (done : (ℕ × ℕ) × List ℕ) :
    ∀ fuel, (outSupDescStep par)^[fuel] (.inr done) = .inr done
  | 0 => rfl
  | fuel + 1 => by
    rw [Function.iterate_succ_apply, outSupDescStep, outSupDescStep_inr par done fuel]

private theorem outSupUnwind_cons (D : AugDag) (r : ℕ × ℕ) (d : ℕ) (stk : List ℕ)
    {n' m' : ℕ} {ρ' : SubstExpr} (hd : D.nodes[d]? = some (DagNode.subst n' m' ρ')) :
    outSupUnwind D r (d :: stk) = outSupUnwind D (ρ'.inputImage m' r.1 r.2) stk := by
  simp [outSupUnwind, hd]

private theorem outSupportDesc_eq_iter (D : AugDag) (K : DagCache) (w : ℕ) :
    ∀ fuel i stk,
      outSupUnwind D (D.outSupportDesc K fuel i w) stk =
        match (outSupDescStep ((D, K), w))^[fuel] (.inl (i, stk)) with
        | .inl (i', stk') => outSupUnwind D (0, K.outputCount i') stk'
        | .inr (r, stk') => outSupUnwind D r stk'
  | 0, i, stk => rfl
  | fuel + 1, i, stk => by
    rw [Dag.outSupportDesc, Function.iterate_succ_apply, outSupDescStep]
    dsimp only
    cases hx : D.nodes[i]? with
    | none => rw [outSupDescStep_inr]
    | some nd =>
      cases nd with
      | subst n m ρ => rw [outSupDescStep_inr]
      | comp n d c =>
        dsimp only
        cases hxd : D.nodes[d]? with
        | none => rw [outSupDescStep_inr]
        | some xd =>
          cases xd with
          | subst n' m' ρ' =>
            dsimp only
            split_ifs with hlt
            · rw [← outSupUnwind_cons D _ d stk hxd]
              exact outSupportDesc_eq_iter D K w fuel c (d :: stk)
            · rw [outSupDescStep_inr]
          | _ => rw [outSupDescStep_inr]
      | _ => rw [outSupDescStep_inr]

private theorem outSupDescStep_polyTime :
    ComputableInPolyTime (fun q : ((AugDag × DagCache) × ℕ) × OutSupState => outSupDescStep q.1 q.2)
      (encProd (encProd (encProd eAugDag eDagCache) encNat) eOutSupState) eOutSupState := by
  let encPar := encProd (encProd eAugDag eDagCache) encNat
  let encQ := encProd encPar eOutSupState
  let encL := encProd encUnary (encList encUnary)
  let encR := encProd (encProd encNat encNat) (encList encUnary)
  have hres := sumElimPair (snd encPar eOutSupState)
    (by
      let enc1 := encProd encQ encL
      poly_fields ⟨⟨⟨⟨hD, hK⟩, hw⟩, _⟩, hi, hstk⟩ from enc1
      have hns := augDag_nodes_polyTime hD
      have hget := ComputableInPolyTime.getElem? (encA := eAugNode) hns hi
      have hdflt : ComputableInPolyTime
          (fun p : (((AugDag × DagCache) × ℕ) × OutSupState) × (ℕ × List ℕ) =>
            (Sum.inr ((0, (p.1.1.1.2).outputCount p.2.1), p.2.2) : OutSupState))
          enc1 eOutSupState :=
        (sumInr encL encR).comp (((const 0).prod (dagCache_outputCount_polyTime hK hi)).prod hstk)
      exact optionElimPair hget hdflt
        ((eAugNodeData_elim_polyTime
          (hdflt.comp (fst enc1 _))
          (hdflt.comp (fst enc1 _))
          -- comp
          (by
            let encB := encProd enc1 (encProd encNat (encProd encUnary encUnary))
            poly_fields ⟨hp, hn, hd, hc⟩ from encB
            have hD' := hD.comp hp; have hK' := hK.comp hp; have hw' := hw.comp hp
            have hstk' := hstk.comp hp; have hdflt' := hdflt.comp hp
            have hns' := augDag_nodes_polyTime hD'
            have hgetD := ComputableInPolyTime.getElem? (encA := eAugNode) hns' hd
            exact optionElimPair hgetD hdflt'
              ((eAugNodeData_elim_polyTime
                (hdflt'.comp (fst encB _)) (hdflt'.comp (fst encB _))
                (hdflt'.comp (fst encB _)) (hdflt'.comp (fst encB _))
                (hdflt'.comp (fst encB _)) (hdflt'.comp (fst encB _))
                (hdflt'.comp (fst encB _))
                -- subst
                (by
                  have hpp := fst encB (encProd encNat (encProd encNat eSubstExpr))
                  have hlt := binary_lt' (hw'.comp hpp)
                    (binary_add' (hn.comp hpp)
                      (dagCache_size_polyTime (hK'.comp hpp) (hc.comp hpp)))
                  exact ite_decide hlt
                    ((sumInl encL encR).comp
                      ((hc.comp hpp).prod (cons' (hd.comp hpp) (hstk'.comp hpp))))
                    (hdflt'.comp hpp))
                (hdflt'.comp (fst encB _)) (hdflt'.comp (fst encB _))
                (hdflt'.comp (fst encB _))).comp
                ((fst encB eAugNode).prod (augNodeToData_polyTime (snd encB eAugNode)))))
          (hdflt.comp (fst enc1 _))
          (hdflt.comp (fst enc1 _))
          (hdflt.comp (fst enc1 _))
          (hdflt.comp (fst enc1 _))
          -- subst
          (by
            let encB := encProd enc1 (encProd encNat (encProd encNat eSubstExpr))
            poly_fields ⟨hp, hn, hm, hρ⟩ from encB
            have hw' := hw.comp hp; have hstk' := hstk.comp hp
            have hr := ite_decide (binary_eq' hw' hn)
              (substExpr_constSupport_polyTime hρ hm (const false))
              (ite_decide (binary_eq' hw' (binary_add' hn (const 1)))
                (substExpr_constSupport_polyTime hρ hm (const true))
                ((const 0).prod hm))
            exact (sumInr encL encR).comp (hr.prod hstk'))
          (hdflt.comp (fst enc1 _))
          (hdflt.comp (fst enc1 _))
          (hdflt.comp (fst enc1 _))).comp
          ((fst enc1 eAugNode).prod (augNodeToData_polyTime (snd enc1 eAugNode)))))
    ((sumInr encL encR).comp (snd encQ encR))
  refine hres.of_enc_eq fun q => ?_
  apply congrArg eOutSupState
  rcases q with ⟨⟨⟨D, K⟩, w⟩, st⟩
  cases st with
  | inr done => rfl
  | inl x =>
    rcases x with ⟨i, stk⟩
    dsimp only [Function.comp_apply, outSupDescStep, Sum.elim_inl]
    cases h : D.nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | subst n m ρ =>
        simp only [Option.elim_some, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
          Sum.elim_inr, Sum.elim_inl]
      | comp n d c =>
        simp only [Option.elim_some, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
          Sum.elim_inr, Sum.elim_inl]
        cases hd : D.nodes[d]? with
        | none => rfl
        | some xd =>
          cases xd with
          | subst n' m' ρ' =>
            simp only [Option.elim_some, Sum.elim_inr, Sum.elim_inl]
          | _ => simp
      | _ => simp [augNodeToData, eAugNodeData_elim, eAugNodeData_toSum]

private theorem substRangeBound_size_le (s : SubstExpr) (m : ℕ) :
    (s.rangeBound m).size ≤ m.size + 40 * ((eSubstExpr s).length + 10) ^ 3 := by
  have heq : s.rangeBound m = sRangeRun (substToFlat s) 0 m :=
    (sRangeRun_eq (substToFlat s) 0 s (fun k _ => by simp) le_rfl m).symm
  rw [heq]
  have h := sRangeRun_size_le (substToFlat s) 0 m
  have hlen := list_length_le_encList eSubstTok (substToFlat s)
  set L := (eSubstExpr s).length
  have hL : (encList eSubstTok (substToFlat s)).length = L := rfl
  rw [hL] at h
  have hbound : 3 * (substToFlat s).length * (3 * (L + 4) * (L + 4 + 6) + 6) ≤
      40 * (L + 10) ^ 3 := by
    have h1 : (substToFlat s).length ≤ L := hlen
    have h2 : 3 * (L + 4) * (L + 4 + 6) + 6 ≤ 10 * (L + 10) ^ 2 := by nlinarith
    have h3 : 3 * (substToFlat s).length ≤ 3 * (L + 10) := by omega
    nlinarith
  exact h.trans (Nat.add_le_add_left hbound _)

private theorem length_eSubstExpr_cond (R c : ℕ) (loE hiE : SubstExpr) :
    (eSubstExpr loE).length + (eSubstExpr hiE).length + 1 ≤
      (eSubstExpr (.cond R c loE hiE)).length := by
  change (encList eSubstTok (substToFlat loE)).length +
    (encList eSubstTok (substToFlat hiE)).length + 1 ≤
    (encList eSubstTok (.cond R c (substToFlat loE).length ::
      (substToFlat loE ++ substToFlat hiE))).length
  simp only [Cslib.Encoding.length_encList, List.map_cons, List.map_append, List.sum_cons,
    List.sum_append, List.length_cons, List.length_append]
  omega

private theorem length_eSubstExpr_bind (s t : SubstExpr) :
    (eSubstExpr s).length + (eSubstExpr t).length + 1 ≤
      (eSubstExpr (.bind s t)).length := by
  change (encList eSubstTok (substToFlat s)).length +
    (encList eSubstTok (substToFlat t)).length + 1 ≤
    (encList eSubstTok (.bind (substToFlat s).length ::
      (substToFlat s ++ substToFlat t))).length
  simp only [Cslib.Encoding.length_encList, List.map_cons, List.map_append, List.sum_cons,
    List.sum_append, List.length_cons, List.length_append]
  omega

private theorem length_eWireExpr_le_subst_inp (f : WireExpr) :
    (eWireExpr f).length ≤ (eSubstExpr (.inp f)).length := by
  change (eWireExpr f).length ≤ (encList eSubstTok [.inp f]).length
  simp only [Cslib.Encoding.length_encList, List.map_singleton, List.sum_singleton,
    eSubstTok_apply, eSubstTok_toSum, encSum_inl, List.length_cons]
  omega

private theorem length_shiftInterval_size_le {B1 B2 : ℕ} (c : ℕ) (r : ℕ × ℕ)
    (hr1 : r.1.size ≤ B1) (hr2 : r.2.size ≤ B2) :
    (shiftInterval c r).1.size ≤ max c.size B1 + 1 ∧
      (shiftInterval c r).2.size ≤ max c.size B2 + 1 := by
  have := size_shiftInterval_le c r
  exact ⟨by omega, by omega⟩

private theorem length_intervalUnion_size_le (B1 B2 C1 C2 : ℕ) (a b : ℕ × ℕ)
    (ha1 : a.1.size ≤ B1) (ha2 : a.2.size ≤ C1) (hb1 : b.1.size ≤ B2) (hb2 : b.2.size ≤ C2) :
    (intervalUnion a b).1.size ≤ max B1 B2 ∧ (intervalUnion a b).2.size ≤ max C1 C2 := by
  have := size_intervalUnion_le a b
  exact ⟨by omega, by omega⟩

private theorem pow4_ge_lin (n : ℕ) : n + 1 ≤ 10000 * (n + 1) ^ 4 := by
  have : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) (n + 1)
  omega

private theorem pow4_succ_bound (a c : ℕ) (h : a + 1 ≤ c) :
    10000 * (a + 1) ^ 4 + 1 ≤ 10000 * (c + 1) ^ 4 := by
  have : (a + 1) ^ 4 < (c + 1) ^ 4 := Nat.pow_lt_pow_left (by omega) (by decide)
  omega

private theorem pow4_bind_bound (a b c : ℕ) (h : a + b + 1 ≤ c) :
    40 * (a + 10) ^ 3 + 10000 * (b + 1) ^ 4 + 10000 * (a + 1) ^ 4 ≤
      10000 * (c + 1) ^ 4 := by
  have hlen : a + b + 2 ≤ c + 1 := Nat.succ_le_succ h
  refine le_trans ?_ (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left hlen 4))
  ring_nf
  omega

private theorem substInputImage_size_le (s : SubstExpr) :
    ∀ m lo hi,
      (s.inputImage m lo hi).1.size ≤
        max m.size lo.size + 10000 * ((eSubstExpr s).length + 1) ^ 4 ∧
      (s.inputImage m lo hi).2.size ≤
        m.size + 10000 * ((eSubstExpr s).length + 1) ^ 4 := by
  induction s with
  | inp f =>
    intro m lo hi
    simp only [SubstExpr.inputImage]
    have hw := wireInputImage_size_le f m lo hi
    have hfl := length_eWireExpr_le_subst_inp f
    have hpow := pow4_ge_lin (eSubstExpr (.inp f)).length
    have h2 : (f.inputImage m lo hi).2.size ≤ m.size := Nat.size_le_size hw.2
    exact ⟨by omega, by omega⟩
  | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    intro m _ _; simp [SubstExpr.inputImage]
  | cond R c loE hiE ih1 ih2 =>
    intro m lo hi
    have hlen := length_eSubstExpr_cond R c loE hiE
    have hcs : c.size ≤ (eSubstExpr (.cond R c loE hiE)).length := by
      change c.size ≤ (encList eSubstTok (.cond R c (substToFlat loE).length ::
        (substToFlat loE ++ substToFlat hiE))).length
      simp only [Cslib.Encoding.length_encList, List.map_cons, List.sum_cons, List.length_cons,
        eSubstTok_apply, eSubstTok_toSum, encSum_inr, encSum_inl, length_encProd,
        length_encNat_eq_size]
      omega
    have h1 : 10000 * ((eSubstExpr loE).length + 1) ^ 4 ≤
        10000 * ((eSubstExpr (.cond R c loE hiE)).length + 1) ^ 4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
    have h2 := pow4_succ_bound (eSubstExpr hiE).length (eSubstExpr (.cond R c loE hiE)).length
      (by omega)
    have h3 := pow4_ge_lin (eSubstExpr (.cond R c loE hiE)).length
    let leftWidth := if R = 0 then min c m else m
    let rightWidth := if R = 0 then m - c else m
    have hl : leftWidth.size ≤ m.size := Nat.size_le_size (by unfold leftWidth; split <;> omega)
    have hr : rightWidth.size ≤ m.size := Nat.size_le_size (by unfold rightWidth; split <;> omega)
    have ha := ih1 leftWidth lo hi
    have hb := ih2 rightWidth lo hi
    have hs := length_shiftInterval_size_le c _ hb.1 hb.2
    have hu := length_intervalUnion_size_le _ _ _ _ _ _ ha.1 ha.2 hs.1 hs.2
    cases R <;>
      simp only [SubstExpr.inputImage, leftWidth, rightWidth, Nat.succ_ne_zero,
        ↓reduceIte] at hl hr hu ⊢ <;>
      omega
  | bind s t ihs iht =>
    intro m lo hi
    simp only [SubstExpr.inputImage]
    have hrb := substRangeBound_size_le s m
    have ht := iht (s.rangeBound m) lo hi
    have hs := ihs m (t.inputImage (s.rangeBound m) lo hi).1
      (t.inputImage (s.rangeBound m) lo hi).2
    have hlen := length_eSubstExpr_bind s t
    have hcomb := pow4_bind_bound (eSubstExpr s).length (eSubstExpr t).length
      (eSubstExpr (.bind s t)).length hlen
    exact ⟨by omega, by omega⟩

private theorem substConstSupport_le_m (s : SubstExpr) :
    ∀ m b, (s.constSupport m b).1 ≤ m ∧ (s.constSupport m b).2 ≤ m := by
  induction s with
  | inp _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ | bind _ _ =>
    intro m _; simp [SubstExpr.constSupport]
  | const c =>
    intro m b
    by_cases h : c = b <;> simp [SubstExpr.constSupport, h]
  | cond R c loE hiE ih1 ih2 =>
    intro m b
    cases R with
    | succ R' => simp [SubstExpr.constSupport]
    | zero =>
      simp only [SubstExpr.constSupport]
      have ha := ih1 (min c m) b
      have hb := ih2 (m - c) b
      dsimp only [intervalUnion, shiftInterval]
      split_ifs <;> omega

/-- Unconditional polynomial-time computability of `Dag.outSupportDesc`. -/
theorem outSupportDesc_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {fuel i w : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => (D x).outSupportDesc (K x) (fuel x) (i x) (w x))
      encIn (encProd encNat encNat) := by
  let encL := encProd encUnary (encList encUnary)
  let encR := encProd (encProd encNat encNat) (encList encUnary)
  have hinit : ComputableInPolyTime (fun x => (Sum.inl (i x, ([] : List ℕ)) : OutSupState))
      encIn eOutSupState :=
    (sumInl encL encR).comp (hi.prod (const []))
  let N : γ → ℕ := fun x => (encList eAugNode (D x).nodes).length + (eDagCache (K x)).length + 10
  let Q : γ → ℕ := fun x =>
    10000 * (((N x + 1) * (N x + 1)) * ((N x + 1) * (N x + 1)))
  have hQeq : ∀ x, Q x = 10000 * (N x + 1) ^ 4 := fun x => by dsimp only [Q]; ring
  have hiter := (iterateWith_spec (step := outSupDescStep)
    ((hD.prod hK).prod hw) hfuel hinit outSupDescStep_polyTime
    (fun x s st =>
      match st with
      | .inl (i', stk) =>
        i' ≤ max (i x) (N x) ∧ stk.length ≤ s ∧ ∀ d ∈ stk, d ≤ N x
      | .inr (r, stk) =>
        r.1.size ≤ N x ∧ r.2.size ≤ N x ∧ stk.length ≤ s ∧ ∀ d ∈ stk, d ≤ N x)
    (fun _ => ⟨le_max_left _ _, le_rfl, by simp⟩)
    (fun x s st _ hok => by
      cases st with
      | inr done =>
        rcases done with ⟨r, stk⟩
        exact ⟨hok.1, hok.2.1, by omega, hok.2.2.2⟩
      | inl q =>
        rcases q with ⟨i', stk⟩
        obtain ⟨hi', hlen, hmem⟩ := hok
        dsimp only [outSupDescStep]
        have houtLe : ((K x).outputCount i').size ≤ N x :=
          (size_dagCache_outputCount_le (K x) i').trans (by dsimp only [N]; omega)
        cases hnd : (D x).nodes[i']? with
        | none =>
          dsimp only; exact ⟨by simp, houtLe, by omega, hmem⟩
        | some nd =>
          have hfields := (payload_le_length_eAugNode _).trans
            (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd))
          cases nd with
          | subst n m ρ =>
            dsimp only at hfields
            have hmL : m.size ≤ N x := by dsimp only [N]; omega
            dsimp only
            split_ifs
            · have hc := substConstSupport_le_m ρ m false
              exact ⟨(Nat.size_le_size hc.1).trans hmL, (Nat.size_le_size hc.2).trans hmL,
                by omega, hmem⟩
            · have hc := substConstSupport_le_m ρ m true
              exact ⟨(Nat.size_le_size hc.1).trans hmL, (Nat.size_le_size hc.2).trans hmL,
                by omega, hmem⟩
            · exact ⟨by simp, hmL, by omega, hmem⟩
          | comp n d c =>
            dsimp only at hfields
            have hdc : d ≤ N x ∧ c ≤ N x := by dsimp only [N]; omega
            dsimp only
            cases hd : (D x).nodes[d]? with
            | none => dsimp only; exact ⟨by simp, houtLe, by omega, hmem⟩
            | some xd =>
              cases xd with
              | subst n' m' ρ' =>
                dsimp only
                split_ifs
                · refine ⟨le_trans hdc.2 (le_max_right _ _), by simp; omega, fun u hu => ?_⟩
                  rcases List.mem_cons.1 hu with rfl | hu'
                  · exact hdc.1
                  · exact hmem u hu'
                · exact ⟨by simp, houtLe, by omega, hmem⟩
              | _ => dsimp only; exact ⟨by simp, houtLe, by omega, hmem⟩
          | _ => dsimp only; exact ⟨by simp, houtLe, by omega, hmem⟩)
    (size := fun x =>
      4 * (i x + 2 * N x + fuel x * (2 * N x + 1) + 10))
    (by
      have hiPB := hi.polyBounded
      have hfuelPB := hfuel.polyBounded
      have hNPB : PolyBounded (fun x => (encIn x).length) N :=
        ((augDag_nodes_polyTime hD).polyBounded_length.add hK.polyBounded_length).add
          (PolyBounded.const 10)
      exact (PolyBounded.const 4).mul
        ((((hiPB.add ((PolyBounded.const 2).mul hNPB)).add
          (hfuelPB.mul (((PolyBounded.const 2).mul hNPB).add (PolyBounded.const 1)))).add
          (PolyBounded.const 10))))
    (fun x s st hs hok => by
      cases st with
      | inl q =>
        rcases q with ⟨i', stk⟩
        obtain ⟨hi', hlen, hmem⟩ := hok
        have hstkL := length_encList_le_of_forall encUnary stk (N x) (fun d hd => by
          simpa [encUnary_apply] using hmem d hd)
        have hmul : stk.length * (2 * N x + 1) ≤ fuel x * (2 * N x + 1) :=
          Nat.mul_le_mul_right _ (hlen.trans hs)
        enc_len [eOutSupState]
      | inr done =>
        rcases done with ⟨r, stk⟩
        obtain ⟨hr1, hr2, hlen, hmem⟩ := hok
        have hstkL := length_encList_le_of_forall encUnary stk (N x) (fun d hd => by
          simpa [encUnary_apply] using hmem d hd)
        have hmul : stk.length * (2 * N x + 1) ≤ fuel x * (2 * N x + 1) :=
          Nat.mul_le_mul_right _ (hlen.trans hs)
        enc_len [eOutSupState, length_encNat_eq_size])).1
  let pairFn : γ → (ℕ × ℕ) × List ℕ := fun x =>
    match (outSupDescStep ((D x, K x), w x))^[fuel x] (.inl (i x, [])) with
    | .inl (i', stk') => ((0, (K x).outputCount i'), stk')
    | .inr (r, stk') => (r, stk')
  have hpair : ComputableInPolyTime pairFn encIn encR := by
    have h := sumElimPair hiter
      ((((const 0).prod (dagCache_outputCount_polyTime (hK.comp (fst encIn encL))
        (fst' (snd encIn encL)))).prod (snd' (snd encIn encL))))
      (snd encIn encR)
    refine h.of_enc_eq fun x => ?_
    apply congrArg encR
    dsimp only [pairFn]
    cases (outSupDescStep ((D x, K x), w x))^[fuel x] (.inl (i x, [])) <;> rfl
  poly_fields ⟨hr0, hstk0⟩ := hpair
  have hunwStep : ComputableInPolyTime
      (fun q : (AugDag × (ℕ × ℕ)) × ℕ =>
        match q.1.1.nodes[q.2]? with
        | some (.subst _ m' ρ') => ρ'.inputImage m' q.1.2.1 q.1.2.2
        | _ => q.1.2)
      (encProd (encProd eAugDag (encProd encNat encNat)) encUnary) (encProd encNat encNat) := by
    let encP := encProd eAugDag (encProd encNat encNat)
    let encQ := encProd encP encUnary
    poly_fields ⟨⟨hD', hacc⟩, hidx⟩ from encQ
    have hns' := augDag_nodes_polyTime hD'
    have hget := ComputableInPolyTime.getElem? (encA := eAugNode) hns' hidx
    have h := optionElimPair hget hacc
      ((eAugNodeData_elim_polyTime
        (hacc.comp (fst encQ _)) (hacc.comp (fst encQ _))
        (hacc.comp (fst encQ _)) (hacc.comp (fst encQ _))
        (hacc.comp (fst encQ _)) (hacc.comp (fst encQ _))
        (hacc.comp (fst encQ _))
        (by
          poly_fields ⟨hp, hpay⟩ from encProd encQ (encProd encNat (encProd encNat eSubstExpr))
          exact substExpr_inputImage_polyTime (snd' (snd' hpay)) (fst' (snd' hpay))
            (fst' (hacc.comp hp)) (snd' (hacc.comp hp)))
        (hacc.comp (fst encQ _)) (hacc.comp (fst encQ _))
        (hacc.comp (fst encQ _))).comp
        ((fst encQ eAugNode).prod (augNodeToData_polyTime (snd encQ eAugNode))))
    refine h.of_enc_eq fun q => ?_
    apply congrArg (encProd encNat encNat)
    rcases q with ⟨⟨D', acc⟩, d⟩
    dsimp only [Function.comp_apply]
    cases hd : D'.nodes[d]? with
    | none => rfl
    | some nd =>
      cases nd with
      | subst _ m' ρ' => simp [augNodeToData, eAugNodeData_elim, eAugNodeData_toSum]
      | _ => simp [augNodeToData, eAugNodeData_elim, eAugNodeData_toSum]
  have hfold := (foldlWith_spec
    (step := fun (D' : AugDag) (acc : ℕ × ℕ) (d : ℕ) =>
      match D'.nodes[d]? with
      | some (.subst _ m' ρ') => ρ'.inputImage m' acc.1 acc.2
      | _ => acc)
    hD hstk0 hr0 hunwStep
    (fun x consumed acc =>
      acc.1.size ≤ (pairFn x).1.1.size + consumed.length * (N x + Q x) ∧
      acc.2.size ≤ max (pairFn x).1.2.size (N x + Q x))
    (fun _ => ⟨by simp, le_max_left _ _⟩)
    (fun x consumed acc d _ hok => by
      have hmul : (consumed.length + 1) * (N x + Q x) =
          consumed.length * (N x + Q x) + (N x + Q x) := by ring
      cases hd : (D x).nodes[d]? with
      | none => exact ⟨by simp only [List.length_append, List.length_singleton]; omega, hok.2⟩
      | some nd =>
        cases nd with
        | subst n' m' ρ' =>
          have hfields := (payload_le_length_eAugNode _).trans
            (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hd))
          dsimp only at hfields
          have hmL : m'.size ≤ N x ∧ (eSubstExpr ρ').length ≤ N x := by dsimp only [N]; omega
          have hqLe : 10000 * ((eSubstExpr ρ').length + 1) ^ 4 ≤ Q x := by
            rw [hQeq x]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
          have him := substInputImage_size_le ρ' m' acc.1 acc.2
          simp only [List.length_append, List.length_singleton]
          exact ⟨by omega, by omega⟩
        | _ => exact ⟨by simp only [List.length_append, List.length_singleton]; omega, hok.2⟩)
    (size := fun x =>
      4 * (encProd encNat encNat (pairFn x).1).length +
        4 * (pairFn x).2.length * (N x + Q x) + 4 * (N x + Q x) + 10)
    (by
      have hNPB : PolyBounded (fun x => (encIn x).length) N :=
        ((augDag_nodes_polyTime hD).polyBounded_length.add hK.polyBounded_length).add
          (PolyBounded.const 10)
      have hN1 := hNPB.add (PolyBounded.const 1)
      have hQPB : PolyBounded (fun x => (encIn x).length) Q :=
        (PolyBounded.const 10000).mul ((hN1.mul hN1).mul (hN1.mul hN1))
      have hstkPB : PolyBounded (fun x => (encIn x).length) (fun x => (pairFn x).2.length) := by
        obtain ⟨b, hb, hle⟩ := hstk0.polyBounded_length
        exact ⟨b, hb, fun x => (list_length_le_encList encUnary (pairFn x).2).trans (hle x)⟩
      exact ((((PolyBounded.const 4).mul hr0.polyBounded_length).add
        (((PolyBounded.const 4).mul hstkPB).mul (hNPB.add hQPB))).add
        ((PolyBounded.const 4).mul (hNPB.add hQPB))).add (PolyBounded.const 10))
    (fun x consumed acc hpref hok => by
      have hcl : consumed.length ≤ (pairFn x).2.length := by
        obtain ⟨t, ht⟩ := hpref; rw [← ht, List.length_append]; omega
      have hmul : consumed.length * (N x + Q x) ≤ (pairFn x).2.length * (N x + Q x) :=
        Nat.mul_le_mul_right _ hcl
      have h4 : 4 * (pairFn x).2.length * (N x + Q x) =
          4 * ((pairFn x).2.length * (N x + Q x)) := by ring
      have hr0L : (pairFn x).1.1.size ≤ (encProd encNat encNat (pairFn x).1).length ∧
          (pairFn x).1.2.size ≤ (encProd encNat encNat (pairFn x).1).length := by
        enc_len [length_encNat_eq_size]
      enc_len [length_encNat_eq_size])).1
  refine hfold.of_enc_eq fun x => ?_
  apply congrArg (encProd encNat encNat)
  have heq := outSupportDesc_eq_iter (D x) (K x) (w x) (fuel x) (i x) []
  simp only [outSupUnwind, List.foldl_nil] at heq
  rw [heq]
  dsimp only [pairFn]
  cases (outSupDescStep ((D x, K x), w x))^[fuel x] (.inl (i x, [])) <;> rfl

end OutSupportDesc

/-! ### Section 3: Continuation stack machine `outDescBounded` and `Dag.outSteps` -/

section OutDescBounded

/-- Wire cap for a `Dag` and its cache: strictly exceeds every wire of every node in any
well-formed `WiresBounded` `Dag`. -/
def dagWireCap (D : AugDag) (K : DagCache) : ℕ :=
  (D.nodes.map DagNode.inputs).foldl max 0 + K.sizes.foldl max 0 + K.outputs.foldl max 0 + 1

private theorem augNode_inputs_polyTime {γ : Type} {encIn : γ ↪ List Bool} {x : γ → AugNode}
    (hx : ComputableInPolyTime x encIn eAugNode) :
    ComputableInPolyTime (fun z => (x z).inputs) encIn encNat := by
  have h := (eAugNodeData_elim_polyTime
    (fst' (snd encIn _))
    (fst' (snd encIn _))
    (fst' (snd encIn _))
    (fst' (snd encIn _))
    (binary_mul' (fst' (snd' (snd encIn _))) (fst' (snd encIn _)))
    (binary_add' (fst' (snd encIn _)) (fst' (snd' (snd encIn _))))
    (fst' (snd encIn _))
    (fst' (snd encIn _))
    (fst' (snd encIn _))
    (fst' (snd encIn _))
    (binary_mul' (const 2) (snd encIn encNat))).comp (id'.prod (augNodeToData_polyTime hx))
  refine h.of_enc_eq fun z => ?_
  apply congrArg encNat
  dsimp only [Function.comp_apply]
  generalize x z = nd
  cases nd <;> simp [DagNode.inputs, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum]; omega

theorem dagWireCap_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache) :
    ComputableInPolyTime (fun z => dagWireCap (D z) (K z)) encIn encNat := by
  unfold dagWireCap
  have hInps : ComputableInPolyTime (fun z => (D z).nodes.map DagNode.inputs)
      encIn (encList encNat) :=
    (map (augNode_inputs_polyTime (encIn := eAugNode) id')).comp (augDag_nodes_polyTime hD)
  exact binary_add'
    (binary_add' (binary_add' (listMax_binary hInps) (listMax_binary (eDagCache_sizes_polyTime hK)))
      (listMax_binary (eDagCache_outputs_polyTime hK)))
    (const 1)

theorem dagWireCap_inputs_add_size_lt {D : AugDag} {K : DagCache} {j : ℕ}
    (hj : j < D.nodes.length) :
    D.inputs j + K.size j < dagWireCap D K := by
  have hget : D.nodes[j]? = some D.nodes[j] := List.getElem?_eq_getElem hj
  have hmemIn : D.inputs j ∈ D.nodes.map DagNode.inputs := by
    rw [D.inputs_of_getElem? hget]
    exact List.mem_map.2 ⟨D.nodes[j], List.getElem_mem hj, rfl⟩
  have hinLe : D.inputs j ≤ (D.nodes.map DagNode.inputs).foldl max 0 :=
    le_foldl_max_of_mem hmemIn
  have hszLe : K.size j ≤ K.sizes.foldl max 0 :=
    getD_zero_le_foldl_max K.sizes j
  unfold dagWireCap
  omega

theorem dagWireCap_outputCount_lt {D : AugDag} {K : DagCache} {j : ℕ} :
    K.outputCount j < dagWireCap D K := by
  have hoLe : K.outputCount j ≤ K.outputs.foldl max 0 :=
    getD_zero_le_foldl_max K.outputs j
  unfold dagWireCap
  omega

theorem dagWireCap_size_lt {D : AugDag} {K : DagCache} {j : ℕ} :
    K.size j < dagWireCap D K := by
  have hsLe : K.size j ≤ K.sizes.foldl max 0 :=
    getD_zero_le_foldl_max K.sizes j
  unfold dagWireCap
  omega

theorem dagWireCap_inputs_lt {D : AugDag} {K : DagCache} {j : ℕ} (hj : j < D.nodes.length) :
    D.inputs j < dagWireCap D K := by
  have hget : D.nodes[j]? = some D.nodes[j] := List.getElem?_eq_getElem hj
  have hmemIn : D.inputs j ∈ D.nodes.map DagNode.inputs := by
    rw [D.inputs_of_getElem? hget]
    exact List.mem_map.2 ⟨D.nodes[j], List.getElem_mem hj, rfl⟩
  have hinLe := le_foldl_max_of_mem hmemIn
  unfold dagWireCap
  omega

theorem dagWireCap_code_out_lt {D : AugDag} (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D)
    {j w : ℕ} (hj : j < D.nodes.length) (hw : w ∈ (D.code j).2) :
    w < dagWireCap D K := by
  have h1 := (hB.1 j).2 w hw
  rw [← (hK j).1] at h1
  exact lt_trans h1 (dagWireCap_inputs_add_size_lt hj)

theorem dagWireCap_code_arg_lt {D : AugDag} (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D)
    {j w : ℕ} (hj : j < D.nodes.length) (hw : w ∈ argWires (D.code j)) :
    w < dagWireCap D K := by
  have h1 := (hB.1 j).1 w hw
  rw [← (hK j).1] at h1
  exact lt_trans h1 (dagWireCap_inputs_add_size_lt hj)

/-- Continuation frame shared by `outDescBounded` and `gateDescBounded`. -/
inductive OutCont
  | shift (n off : ℕ)
  | rep (n sc k q : ℕ)
  | parL (n p : ℕ)
  | parR (n p sa : ℕ)
  | compC (fuel c n sc mc : ℕ)
  | bal (fuel balNode bf lo len : ℕ)

/-- Compact encoding of `OutCont`: fuels/nodes in unary, wire/count parameters in binary. -/
enc_inductive eOutCont : OutCont where
  | shift : encNat, encNat
  | rep : encNat, encNat, encNat, encNat
  | parL : encNat, encNat
  | parR : encNat, encNat, encNat
  | compC : encUnary, encUnary, encNat, encNat, encNat
  | bal : encUnary, encUnary, encUnary, encNat, encNat

attribute [nolint defsWithUnderscore] eOutCont_toSum eOutCont_elim

/-- Stack-machine state for `outDescBounded` and wire relabeling in `gateDescBounded`. -/
inductive OutState
  | call (fuel i o : ℕ) (ks : List OutCont)
  | ret (val : Option ℕ) (ks : List OutCont)
  | fail

/-- Compact encoding of `OutState`. -/
enc_inductive eOutState : OutState where
  | call : encUnary, encUnary, encNat, (encList eOutCont)
  | ret : (encOption encNat), (encList eOutCont)
  | fail

attribute [nolint defsWithUnderscore] eOutState_toSum eOutState_elim

def outRetWire (wireCap w : ℕ) (ks : List OutCont) : OutState :=
  if w ≤ wireCap then .ret (some w) ks else .fail

def outRetOpt (wireCap : ℕ) (val : Option ℕ) (ks : List OutCont) : OutState :=
  match val with
  | none => .ret none []
  | some w => outRetWire wireCap w ks

/-- One step of the `OutState` continuation machine. -/
def outRunStep (par : (AugDag × DagCache) × ℕ) (st : OutState) : OutState :=
  let D := (Prod.fst ∘ Prod.fst) par
  let K := (Prod.snd ∘ Prod.fst) par
  let wireCap := par.2
  match st with
  | .fail => .fail
  | .ret none _ => .ret none []
  | .ret (some w) [] => .ret (some w) []
  | .ret (some w) (k :: ks) =>
    match k with
    | .shift n off => outRetWire wireCap (Circuit.shiftCodeWire n off w) ks
    | .rep n sc k' q => outRetWire wireCap (Circuit.replicateWire n sc k' q w) ks
    | .parL n p => outRetWire wireCap (dagParLeft n p w) ks
    | .parR n p sa => outRetWire wireCap (Circuit.shiftCodeWire (n + p) sa (dagParRight n p w)) ks
    | .compC f c n sc mc =>
      if w < mc then
        if w ≤ wireCap then .call f c w ks else .fail
      else outRetWire wireCap (n + sc + (w - mc)) ks
    | .bal f balNode bf lo len =>
      match D.nodes[balNode]? with
      | some (.balanced n op _ _ fam) =>
        let sop := K.size op
        let oop := K.outputCount op
        let h := len / 2
        let sL := dagBalSize sop fam lo h
        let sR := dagBalSize sop fam (lo + h) (len - h)
        let oL := dagBalOutputs oop fam lo h
        let oR := dagBalOutputs oop fam (lo + h) (len - h)
        if w < oL + oR then
          if w < oL then
            match bf with
            | 0 => .ret (some 0) ks
            | bf' + 1 =>
              if h ≤ 1 then outRetWire wireCap ((DagCodeFamily.member fam lo).2[w]?.getD 0) ks
              else if w ≤ wireCap then .call f op w (.bal f balNode bf' lo h :: ks) else .fail
          else
            match bf with
            | 0 => .ret (some 0) ks
            | bf' + 1 =>
              if len - h ≤ 1 then
                outRetWire wireCap
                  (((DagCodeFamily.member fam (lo + h)).2[w - oL]?.map
                    (Circuit.shiftCodeWire n sL)).getD 0) ks
              else if sL ≤ wireCap ∧ w - oL ≤ wireCap then
                .call f op (w - oL) (.bal f balNode bf' (lo + h) (len - h) :: .shift n sL :: ks)
              else .fail
        else outRetWire wireCap (n + (sL + sR) + (w - (oL + oR))) ks
      | _ => .fail
  | .call fuel i o ks =>
    if o ≤ wireCap then
      match fuel with
      | 0 => .ret none []
      | f + 1 =>
        match D.nodes[i]? with
        | none => .ret none []
        | some (.leaf _ cd) => outRetOpt wireCap cd.2[o]? ks
        | some (.gen _ fam t) => outRetOpt wireCap (DagCodeFamily.member fam t).2[o]? ks
        | some (.comp n d c) =>
          .call f d o (.compC f c n (K.size c) (K.outputCount c) :: ks)
        | some (.append n c d) =>
          if o < K.outputCount c then .call f c o ks
          else .call f d (o - K.outputCount c) (.shift n (K.size c) :: ks)
        | some (.replicate n k c) =>
          if 0 < K.outputCount c ∧ o / K.outputCount c < k then
            .call f c (o % K.outputCount c)
              (.rep n (K.size c) k (o / K.outputCount c) :: ks)
          else .ret none []
        | some (.parallel n p a b) =>
          if o < K.outputCount a then .call f a o (.parL n p :: ks)
          else .call f b (o - K.outputCount a) (.parR n p (K.size a) :: ks)
        | some (.wire _ m e) =>
          if o < m then outRetWire wireCap (e.eval o) ks else .ret none []
        | some (.subst n m ρ) =>
          if o < m then outRetWire wireCap (dagSubstWire n (ρ.eval o)) ks else .ret none []
        | some (.pi n k fam) =>
          if o < memberOutputSum fam k then
            let t := dagLocate (memberOutputSum fam) k o
            outRetOpt wireCap
              (((DagCodeFamily.member fam t).2[o - memberOutputSum fam t]?).map
                (Circuit.shiftCodeWire n (memberSizeSum fam t))) ks
          else .ret none []
        | some (.balanced _ op unit k fam) =>
          if k = 0 then .call f unit o ks
          else if k ≤ 1 then outRetOpt wireCap (DagCodeFamily.member fam 0).2[o]? ks
          else .call f op o (.bal f i (dagBalFuel k - 1) 0 k :: ks)
        | some (.propagate count) =>
          if o < count then outRetWire wireCap (2 * count + 2 * (o + 1)) ks else .ret none []
    else .fail

/-- Run the `OutState` machine for `steps` steps. -/
def outRun (D : AugDag) (K : DagCache) (wireCap steps : ℕ) (st : OutState) : OutState :=
  (outRunStep ((D, K), wireCap))^[steps] st

/-- Bounded-step output descent: returns `some (D.outDesc K fuel i o)` when `steps` suffices, and
`none` if the step budget or wire cap is exceeded. -/
def outDescBounded (D : AugDag) (K : DagCache) (steps fuel i o : ℕ) : Option (Option ℕ) :=
  match outRun D K (dagWireCap D K + o) steps (.call fuel i o []) with
  | .ret val [] => some val
  | _ => none

/-- Exact step-budget recurrence for `outDescBounded` and `gateDescBounded`. -/
def dagOutStepsStep (x : AugNode) (get : ℕ → ℕ) : ℕ :=
  match x with
  | .leaf .. | .gen .. | .wire .. | .subst .. | .pi .. | .propagate .. => 1
  | .append _ c d => max (get c) (get d) + 2
  | .parallel _ _ a b => max (get a) (get b) + 2
  | .replicate _ _ c => get c + 2
  | .comp _ d c => get d + get c + 2
  | .balanced _ op unit k _ =>
    if k = 0 then get unit + 1
    else if k ≤ 1 then 1
    else dagBalFuel k * (get op + 3) + 2

theorem dagOutStepsStep_congr (x : AugNode) {g g' : ℕ → ℕ}
    (h : ∀ j ∈ x.children, g j = g' j) : dagOutStepsStep x g = dagOutStepsStep x g' := by
  cases x <;> simp_all [dagOutStepsStep, DagNode.children]

/-- Upper bound on the number of `outRunStep` iterations required to evaluate any output or gate
wire relabeling of node `i`. -/
def dagOutSteps (D : AugDag) : ℕ → ℕ :=
  D.fold dagOutStepsStep 1

theorem dagOutSteps_of_getElem? {D : AugDag} (hD : D.ChildrenEarlier) {i : ℕ} {x : AugNode}
    (hx : D.nodes[i]? = some x) : dagOutSteps D i = dagOutStepsStep x (dagOutSteps D) :=
  D.fold_of_getElem? _ _ hx (fun _ => hD.lt hx) fun _ _ => dagOutStepsStep_congr x

private theorem sizeSum_mono (fam : AugFamily) : Monotone (memberSizeSum fam) := by
  intro a b hab
  rw [DagCodeFamilySums.memberSizeSum_eq, DagCodeFamilySums.memberSizeSum_eq]
  rw [show b = a + (b - a) by omega, dagPrefix, dagPrefix, dag_sum_range_add]
  exact Nat.le_add_right _ _

/-- The two intervals share a prefix boundary, and their parent adds one operator. -/
private theorem dagBalSize_halves (sop : ℕ) (fam : AugFamily) (lo : ℕ) {len : ℕ}
    (hlen : 2 ≤ len) :
    dagBalSize sop fam lo (len / 2) +
      dagBalSize sop fam (lo + len / 2) (len - len / 2) + sop = dagBalSize sop fam lo len := by
  have left := sizeSum_mono fam (show lo ≤ lo + len / 2 by omega)
  have right := sizeSum_mono fam (show lo + len / 2 ≤ lo + len by omega)
  have ops : (len - 1) * sop =
      (len / 2 - 1) * sop + (len - len / 2 - 1) * sop + sop := by
    rw [← Nat.add_mul, ← Nat.succ_mul]
    congr 1
    omega
  unfold dagBalSize
  rw [show lo + len / 2 + (len - len / 2) = lo + len by omega, ops]
  omega

private theorem dagBalSize_le_full (sop : ℕ) (fam : AugFamily) {lo len k : ℕ}
    (hlo : lo + len ≤ k) (hlen : 1 ≤ len) :
    dagBalSize sop fam lo len ≤ memberSizeSum fam k + (k - 1) * sop := by
  unfold dagBalSize
  have h1 := sizeSum_mono fam hlo
  have h2 : (len - 1) * sop ≤ (k - 1) * sop := Nat.mul_le_mul_right sop (by omega)
  omega

/-- Unwinding a balanced continuation computes its wire and keeps it within the block.
The caller supplies the operator evaluation, either inductively or from a completed run. -/
theorem outRun_bal_eval {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {wireCap : ℕ} (hcap : dagWireCap D K ≤ wireCap)
    {f balNode n op unit k : ℕ} {fam : AugFamily}
    (hbal : D.nodes[balNode]? = some (.balanced n op unit k fam))
    (hbalLt : balNode < D.nodes.length) (hopLt : op < f)
    (hOpEval : ∀ o ks, o ≤ wireCap →
      match D.outDesc K f op o with
      | some w =>
        ∃ s ≤ dagOutSteps D op,
          (outRunStep ((D, K), wireCap))^[s] (.call f op o ks) = .ret (some w) ks
      | none =>
        ∃ s ≤ dagOutSteps D op,
          (outRunStep ((D, K), wireCap))^[s] (.call f op o ks) = .ret none []) :
    ∀ bf lo len, 2 ≤ len → lo + len ≤ k → 2 * len ≤ 2 ^ (bf + 1) →
      ∀ w ks, w < (D.code op).2.length + (D.code op).2.length + (D.code op).1.length →
        ∃ s ≤ bf * (dagOutSteps D op + 3) + 1,
          (outRunStep ((D, K), wireCap))^[s] (.ret (some w) (.bal f balNode bf lo len :: ks)) =
            .ret (some (dagBalWire n fam (K.size op) (K.outputCount op)
              (D.outDesc K f op) bf lo len w)) ks ∧
          dagBalWire n fam (K.size op) (K.outputCount op) (D.outDesc K f op) bf lo len w <
            n + dagBalSize (K.size op) fam lo len := by
  have hWB := hB.2.2.2.2.2.1 balNode n op unit k fam hbal
  have hopOut : ∀ o, D.outDesc K f op o = (D.code op).2[o]? :=
    fun o => D.outDesc_eq hD hK f op hopLt o
  have hInpN : D.inputs balNode = n := by rw [D.inputs_of_getElem? hbal]; rfl
  intro bf
  induction bf with
  | zero =>
    intro lo len hlen _ hpow _ _ _
    omega
  | succ bf' ih =>
    intro lo len hlen hlo hpow w ks hw
    have hkNe : k ≠ 0 := by omega
    have hKbal : K.size balNode = memberSizeSum fam k + (k - 1) * K.size op := by
      rw [(hK balNode).1, hD.code_eq hbal]
      simp only [DagNode.eval, (hK op).1, DagCodeFamilySums.memberSizeSum_eq, dagPrefix]
      rw [length_balancedCode _ _ _ (by simp; omega)]
      simp [Function.comp_def]
    have hbalSizeLe : ∀ lo' len', 1 ≤ len' → lo' + len' ≤ k →
        dagBalSize (K.size op) fam lo' len' ≤ K.size balNode := fun lo' len' h1 h2 => by
      rw [hKbal]; exact dagBalSize_le_full (K.size op) fam h2 h1
    have hloL : 1 ≤ len / 2 := by omega
    have hloR : 1 ≤ len - len / 2 := by omega
    have hhalves := dag_halves_le hlen hpow
    set sop := K.size op
    set oop := K.outputCount op
    set h := len / 2
    set sL := dagBalSize sop fam lo h
    set sR := dagBalSize sop fam (lo + h) (len - h)
    set oL := dagBalOutputs oop fam lo h
    set oR := dagBalOutputs oop fam (lo + h) (len - h)
    have hsEq : sL + sR + sop = dagBalSize sop fam lo len :=
      dagBalSize_halves sop fam lo hlen
    have outputs (start size : ℕ) (fits : start + size ≤ k) :
        dagBalOutputs oop fam start size = (D.code op).2.length := by
      unfold dagBalOutputs
      split_ifs
      · rw [DagCodeFamilySums.memberOutputSum_eq, DagCodeFamilySums.memberOutputSum_eq,
          Dag.dagPrefix_succ, Nat.add_sub_cancel_left, (hWB.2.2 start (by omega)).2]
      · exact (hK op).2.1
    have hoL_eq : oL = (D.code op).2.length := outputs lo h (by omega)
    have hoR_eq : oR = (D.code op).2.length := outputs (lo + h) (len - h) (by omega)
    have hsL_lt : sL < dagWireCap D K :=
      lt_of_le_of_lt (hbalSizeLe lo h hloL (by omega)) dagWireCap_size_lt
    have hnAddSize : n + dagBalSize sop fam lo len ≤ wireCap := by
      have h1 : dagBalSize sop fam lo len ≤ K.size balNode := hbalSizeLe lo len (by omega) hlo
      have h2 := dagWireCap_inputs_add_size_lt (K := K) hbalLt
      omega
    have hwire_unfold : dagBalWire n fam sop oop (D.outDesc K f op) (bf' + 1) lo len w =
        if w < oL + oR then
          (if w < oL then dagBalOut n fam sop oop (D.outDesc K f op) (bf' + 1) lo h w
           else (dagBalOut n fam sop oop (D.outDesc K f op) (bf' + 1) (lo + h) (len - h)
             (w - oL)).map (Circuit.shiftCodeWire n sL)).getD 0
        else n + (sL + sR) + (w - (oL + oR)) := by
      simp only [dagBalWire, dagCompWire, dagAppendOut, sL, sR, oL, oR, h]
    by_cases htot : w < oL + oR
    · by_cases hL : w < oL
      · by_cases hh1 : h ≤ 1
        · -- Left half is a single member `lo`
          have hStep1 : outRunStep ((D, K), wireCap)
              (.ret (some w) (.bal f balNode (bf' + 1) lo len :: ks)) =
              outRetWire wireCap ((DagCodeFamily.member fam lo).2[w]?.getD 0) ks := by
            dsimp only [outRunStep, Function.comp_apply]
            rw [hbal]
            dsimp only
            rw [ite_eq_left htot, ite_eq_left hL, ite_eq_left hh1]
          have hwMem : w < (DagCodeFamily.member fam lo).2.length := by
            rw [(hWB.2.2 lo (by omega)).2, ← hoL_eq]; exact hL
          have hresEq : dagBalWire n fam sop oop (D.outDesc K f op) (bf' + 1) lo len w =
              (DagCodeFamily.member fam lo).2[w]?.getD 0 := by
            rw [hwire_unfold, ite_eq_left htot, ite_eq_left hL, dagBalOut, ite_eq_left hh1]
          have hvLt : (DagCodeFamily.member fam lo).2[w]?.getD 0 <
              n + dagBalSize sop fam lo len := by
            rw [List.getElem?_eq_getElem hwMem, Option.getD_some]
            have hcb := (hWB.2.2 lo (by omega)).1.2 _ (List.getElem_mem hwMem)
            have hsz1 : (DagCodeFamily.member fam lo).1.length = sL := by
              have hhEq : h = 1 := by omega
              have h1 := dagBalSize_eq (lo := lo) n fam (D.code op) (D.code unit) hloL
              rw [← (hK op).1] at h1
              dsimp only [sL]; rw [h1, hhEq, dagBalancedRange_one]
            omega
          refine ⟨1, by omega, ?_, by rw [hresEq]; exact hvLt⟩
          rw [Function.iterate_one, hStep1, outRetWire, ite_eq_left (by omega), hresEq]
        · -- Left half recurses with `h ≥ 2`
          have hwLe : w ≤ wireCap := by
            have := dagWireCap_outputCount_lt (D := D) (K := K) (j := op)
            rw [(hK op).2.1] at this; omega
          have hStep1 : outRunStep ((D, K), wireCap)
              (.ret (some w) (.bal f balNode (bf' + 1) lo len :: ks)) =
              .call f op w (.bal f balNode bf' lo h :: ks) := by
            dsimp only [outRunStep, Function.comp_apply]
            rw [hbal]
            dsimp only
            rw [ite_eq_left htot, ite_eq_left hL, ite_eq_right hh1, ite_eq_left hwLe]
          have hwOp : w < (D.code op).2.length := hoL_eq ▸ hL
          have hopSome : D.outDesc K f op w = some ((D.code op).2[w]'hwOp) := by
            rw [hopOut w, List.getElem?_eq_getElem hwOp]
          set w' := (D.code op).2[w]'hwOp
          have hEvalOp := hOpEval w (.bal f balNode bf' lo h :: ks) hwLe
          rw [hopSome] at hEvalOp
          obtain ⟨s1, hs1, hrun1⟩ := hEvalOp
          have hw'Lt : w' < (D.code op).2.length + (D.code op).2.length + (D.code op).1.length := by
            have h1 := (hB.1 op).2 w' (List.getElem_mem hwOp)
            rw [hWB.2.1] at h1; exact h1
          obtain ⟨s2, hs2, hrun2, hvLt2⟩ := ih lo h (by omega) (by omega) hhalves.1 w' ks hw'Lt
          have hresEq : dagBalWire n fam sop oop (D.outDesc K f op) (bf' + 1) lo len w =
              dagBalWire n fam sop oop (D.outDesc K f op) bf' lo h w' := by
            rw [hwire_unfold, ite_eq_left htot, ite_eq_left hL, dagBalOut_succ, ite_eq_right hh1,
              hopSome, Option.map_some, Option.getD_some]
          refine ⟨s2 + (s1 + 1), ?_, ?_, ?_⟩
          · have hmul : (bf' + 1) * (dagOutSteps D op + 3) =
                bf' * (dagOutSteps D op + 3) + (dagOutSteps D op + 3) := by ring
            omega
          · rw [Function.iterate_add_apply, Function.iterate_succ_apply, hStep1, hrun1, hrun2,
              hresEq]
          · rw [hresEq]; omega
      · -- Right half `oL ≤ w < oL + oR`
        by_cases hh1 : len - h ≤ 1
        · have hStep1 : outRunStep ((D, K), wireCap)
              (.ret (some w) (.bal f balNode (bf' + 1) lo len :: ks)) =
              outRetWire wireCap (((DagCodeFamily.member fam (lo + h)).2[w - oL]?.map
                (Circuit.shiftCodeWire n sL)).getD 0) ks := by
            simp [outRunStep, hbal, sop, oop, h, sL, oL, oR, htot, hL, hh1]
          have hwMem : w - oL < (DagCodeFamily.member fam (lo + h)).2.length := by
            rw [(hWB.2.2 (lo + h) (by omega)).2, ← hoR_eq]; omega
          have hresEq : dagBalWire n fam sop oop (D.outDesc K f op) (bf' + 1) lo len w =
              ((DagCodeFamily.member fam (lo + h)).2[w - oL]?.map
                (Circuit.shiftCodeWire n sL)).getD 0 := by
            rw [hwire_unfold, ite_eq_left htot, ite_eq_right hL, dagBalOut, ite_eq_left hh1]
          have hvLt : ((DagCodeFamily.member fam (lo + h)).2[w - oL]?.map
                (Circuit.shiftCodeWire n sL)).getD 0 < n + dagBalSize sop fam lo len := by
            rw [List.getElem?_eq_getElem hwMem, Option.map_some, Option.getD_some]
            have hcb := (hWB.2.2 (lo + h) (by omega)).1.2 _ (List.getElem_mem hwMem)
            have hsz1 : (DagCodeFamily.member fam (lo + h)).1.length = sR := by
              have hhEq : len - h = 1 := by omega
              have h1 := dagBalSize_eq (lo := lo + h) n fam (D.code op) (D.code unit) hloR
              rw [← (hK op).1] at h1
              dsimp only [sR]; rw [h1, hhEq, dagBalancedRange_one]
            unfold Circuit.shiftCodeWire; split_ifs <;> omega
          refine ⟨1, by omega, ?_, by rw [hresEq]; exact hvLt⟩
          rw [Function.iterate_one, hStep1, outRetWire, ite_eq_left (by omega), hresEq]
        · have hwLe : w - oL ≤ wireCap := by
            have := dagWireCap_outputCount_lt (D := D) (K := K) (j := op)
            rw [(hK op).2.1] at this; omega
          have hcond : sL ≤ wireCap ∧ w - oL ≤ wireCap := by omega
          have hStep1 : outRunStep ((D, K), wireCap)
              (.ret (some w) (.bal f balNode (bf' + 1) lo len :: ks)) =
              .call f op (w - oL) (.bal f balNode bf' (lo + h) (len - h) :: .shift n sL :: ks) := by
            dsimp only [outRunStep, Function.comp_apply]
            rw [hbal]
            dsimp only
            rw [ite_eq_left htot, ite_eq_right hL, ite_eq_right hh1, ite_eq_left hcond]
          have hwOp : w - oL < (D.code op).2.length := by rw [← hoR_eq]; omega
          have hopSome : D.outDesc K f op (w - oL) = some ((D.code op).2[w - oL]'hwOp) := by
            rw [hopOut (w - oL), List.getElem?_eq_getElem hwOp]
          set w' := (D.code op).2[w - oL]'hwOp
          have hEvalOp := hOpEval (w - oL)
            (.bal f balNode bf' (lo + h) (len - h) :: .shift n sL :: ks) hwLe
          rw [hopSome] at hEvalOp
          obtain ⟨s1, hs1, hrun1⟩ := hEvalOp
          have hw'Lt : w' < (D.code op).2.length + (D.code op).2.length + (D.code op).1.length := by
            have h1 := (hB.1 op).2 w' (List.getElem_mem hwOp)
            rw [hWB.2.1] at h1; exact h1
          obtain ⟨s2, hs2, hrun2, hvLt2⟩ := ih (lo + h) (len - h) (by omega) (by omega) hhalves.2
            w' (.shift n sL :: ks) hw'Lt
          set v := dagBalWire n fam sop oop (D.outDesc K f op) bf' (lo + h) (len - h) w'
          have hshiftLt : Circuit.shiftCodeWire n sL v < n + dagBalSize sop fam lo len := by
            unfold Circuit.shiftCodeWire; split_ifs <;> omega
          have hStepLast : outRunStep ((D, K), wireCap) (.ret (some v) (.shift n sL :: ks)) =
              .ret (some (Circuit.shiftCodeWire n sL v)) ks := by
            simp only [outRunStep, outRetWire,
              ite_eq_left (show Circuit.shiftCodeWire n sL v ≤
              wireCap by omega)]
          have hresEq : dagBalWire n fam sop oop (D.outDesc K f op) (bf' + 1) lo len w =
              Circuit.shiftCodeWire n sL v := by
            rw [hwire_unfold, ite_eq_left htot, ite_eq_right hL, dagBalOut_succ, ite_eq_right hh1,
              hopSome, Option.map_some, Option.map_some, Option.getD_some]
          refine ⟨s2 + (s1 + 1) + 1, ?_, ?_, ?_⟩
          · have hmul : (bf' + 1) * (dagOutSteps D op + 3) =
                bf' * (dagOutSteps D op + 3) + (dagOutSteps D op + 3) := by ring
            omega
          · rw [Function.iterate_succ_apply', Function.iterate_add_apply,
              Function.iterate_succ_apply, hStep1, hrun1, hrun2, hStepLast, hresEq]
          · rw [hresEq]; exact hshiftLt
    · -- Gate wire of `op`: `w ≥ oL + oR`
      have hresEq : dagBalWire n fam sop oop (D.outDesc K f op) (bf' + 1) lo len w =
          n + (sL + sR) + (w - (oL + oR)) := by
        rw [hwire_unfold, ite_eq_right htot]
      have hvLt : n + (sL + sR) + (w - (oL + oR)) < n + dagBalSize sop fam lo len := by
        have hsopEq : sop = (D.code op).1.length := (hK op).1; omega
      have hStep1 : outRunStep ((D, K), wireCap)
          (.ret (some w) (.bal f balNode (bf' + 1) lo len :: ks)) =
          .ret (some (n + (sL + sR) + (w - (oL + oR)))) ks := by
        simp only [outRunStep, Function.comp_apply, hbal, sop, oop, h, sL, sR, oL, oR, htot,
          ↓reduceIte, outRetWire,
          ite_eq_left (show n + (sL + sR) + (w - (oL + oR)) ≤ wireCap by omega)]
      refine ⟨1, by omega, ?_, by rw [hresEq]; exact hvLt⟩
      rw [Function.iterate_one, hStep1, hresEq]

/-- Missing outputs clear the stack. A successful lookup returns to its caller. -/
private abbrev OutReturns (D : AugDag) (K : DagCache) (wireCap budget : ℕ)
    (start : OutState) (ks : List OutCont) (answer : Option ℕ) : Prop :=
  match answer with
  | some w =>
    ∃ s ≤ budget, (outRunStep ((D, K), wireCap))^[s] start = .ret (some w) ks
  | none =>
    ∃ s ≤ budget, (outRunStep ((D, K), wireCap))^[s] start = .ret none []

private theorem OutReturns.done {D : AugDag} {K : DagCache} {wireCap budget : ℕ}
    {start : OutState} {ks : List OutCont} {answer : Option ℕ}
    (bound : ∀ w, answer = some w → w ≤ wireCap) (room : 1 ≤ budget)
    (step : outRunStep ((D, K), wireCap) start = outRetOpt wireCap answer ks) :
    OutReturns D K wireCap budget start ks answer := by
  cases answer with
  | none => exact ⟨1, room, step⟩
  | some w =>
    refine ⟨1, room, ?_⟩
    rw [Function.iterate_one, step]
    simp [outRetOpt, outRetWire, bound w rfl]

/-- Enter a child and run the continuation only if the child found an output. -/
private theorem OutReturns.map {D : AugDag} {K : DagCache} {wireCap budget cost extra : ℕ}
    {start child : OutState} {ks stk : List OutCont} {answer value : Option ℕ}
    (bound : ∀ w, answer = some w → w ≤ wireCap)
    (run : OutReturns D K wireCap cost child stk value) (f : ℕ → ℕ)
    (eq : answer = value.map f) (room : cost + 1 + extra ≤ budget)
    (step : outRunStep ((D, K), wireCap) start = child)
    (resume : ∀ w, value = some w → f w ≤ wireCap → ∃ t ≤ extra,
      (outRunStep ((D, K), wireCap))^[t] (.ret (some w) stk) = .ret (some (f w)) ks) :
    OutReturns D K wireCap budget start ks answer := by
  subst answer
  cases value with
  | none =>
    obtain ⟨s, hs, result⟩ := run
    refine ⟨s + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply, step, result]
  | some w =>
    obtain ⟨s, hs, result⟩ := run
    obtain ⟨t, ht, finish⟩ := resume w rfl (bound (f w) rfl)
    refine ⟨t + (s + 1), by omega, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, step, result, finish]

/-- The same composition frame handles output lookups and relabeling of gate arguments. -/
private theorem run_comp_frame {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {wireCap : ℕ} (hcap : dagWireCap D K ≤ wireCap)
    {fuel c n w : ℕ} {ks : List OutCont} (hc : c < fuel)
    (run : ∀ v, v ≤ wireCap → OutReturns D K wireCap (dagOutSteps D c)
      (.call fuel c v ks) ks (D.outDesc K fuel c v))
    (hw : dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c) w ≤ wireCap) :
    ∃ s ≤ dagOutSteps D c + 1,
      (outRunStep ((D, K), wireCap))^[s]
        (.ret (some w) (.compC fuel c n (K.size c) (K.outputCount c) :: ks)) =
      .ret (some (dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c) w)) ks := by
  by_cases hwm : w < K.outputCount c
  · have hwCap : w ≤ wireCap :=
      le_of_lt (lt_of_lt_of_le (lt_trans hwm dagWireCap_outputCount_lt) hcap)
    have hcwLt : w < (D.code c).2.length := by rwa [← (hK c).2.1]
    have hcv : D.outDesc K fuel c w = some ((D.code c).2[w]'hcwLt) := by
      rw [D.outDesc_eq hD hK fuel c hc w, List.getElem?_eq_getElem hcwLt]
    have child := run w hwCap
    rw [hcv] at child
    obtain ⟨steps, time, result⟩ := child
    refine ⟨steps + 1, Nat.succ_le_succ time, ?_⟩
    rw [Function.iterate_succ_apply]
    simp [outRunStep, hwm, hwCap, result, dagCompWire, hcv]
  · refine ⟨1, by omega, ?_⟩
    simp only [dagCompWire, hwm, ↓reduceIte] at hw ⊢
    simp [outRunStep, outRetWire, hwm, hw]

theorem outRun_eval {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {wireCap : ℕ} (hcap : dagWireCap D K ≤ wireCap) :
    ∀ fuel i, i < fuel → i < D.nodes.length → ∀ o ks, o ≤ wireCap →
      match D.outDesc K fuel i o with
      | some w =>
        ∃ s ≤ dagOutSteps D i,
          (outRunStep ((D, K), wireCap))^[s] (.call fuel i o ks) = .ret (some w) ks
      | none =>
        ∃ s ≤ dagOutSteps D i,
          (outRunStep ((D, K), wireCap))^[s] (.call fuel i o ks) = .ret none []
  | 0, i, hi, _, _, _, _ => absurd hi (Nat.not_lt_zero i)
  | fuel + 1, i, hi, hiN, o, ks, ho => by
    have hx : D.nodes[i]? = some D.nodes[i] := List.getElem?_eq_getElem hiN
    have hch : ∀ j ∈ D.nodes[i].children, j < i := fun j hj => hD.lt hx hj
    have ih : ∀ j ∈ D.nodes[i].children, ∀ o' ks', o' ≤ wireCap →
        OutReturns D K wireCap (dagOutSteps D j) (.call fuel j o' ks') ks'
          (D.outDesc K fuel j o') :=
      fun j hj => outRun_eval hD hB hK hcap fuel j (by have := hch j hj; omega)
        (by have := hch j hj; omega)
    have hSteps := dagOutSteps_of_getElem? hD hx
    have hOutLt : ∀ w, D.outDesc K (fuel + 1) i o = some w → w ≤ wireCap := fun w hw => by
      rw [D.outDesc_eq hD hK (fuel + 1) i hi o] at hw
      exact le_of_lt (lt_of_lt_of_le (dagWireCap_code_out_lt hB hK hiN (List.mem_of_getElem? hw))
        hcap)
    generalize hnd : D.nodes[i] = nd at hx hch ih hSteps
    cases nd with
    | leaf | gen =>
      refine OutReturns.done hOutLt (by rw [hSteps]; exact le_rfl) ?_
      simp [Dag.outDesc, outRunStep, ho, hx]
    | wire | subst | propagate =>
      refine OutReturns.done hOutLt (by rw [hSteps]; exact le_rfl) ?_
      simp only [Dag.outDesc, outRunStep, Function.comp_apply, ho, hx, ↓reduceIte]
      split <;> rfl
    | pi n k fam =>
      refine OutReturns.done hOutLt (by rw [hSteps]; exact le_rfl) ?_
      simp only [Dag.outDesc, outAt_eq_locate, outRunStep, Function.comp_apply, ho, hx, ↓reduceIte]
      split <;> rfl
    | append n c d =>
      by_cases hoc : o < K.outputCount c
      · refine OutReturns.map hOutLt (ih c (by simp [DagNode.children]) o ks ho) id
          ?_ (extra := 0) ?_ ?_ ?_
        · simp [Dag.outDesc, hx, dagAppendOut, hoc]
        · rw [hSteps, dagOutStepsStep]; omega
        · simp [outRunStep, ho, hx, hoc]
        · exact fun _ _ _ => ⟨0, le_rfl, rfl⟩
      · refine OutReturns.map hOutLt
          (ih d (by simp [DagNode.children]) (o - K.outputCount c) (.shift n (K.size c) :: ks)
            (by omega)) (Circuit.shiftCodeWire n (K.size c)) ?_ (extra := 1) ?_ ?_ ?_
        · simp only [Dag.outDesc, hx, dagAppendOut, hoc, ↓reduceIte]
        · rw [hSteps, dagOutStepsStep]; omega
        · simp [outRunStep, ho, hx, hoc]
        · exact fun w _ hw => ⟨1, le_rfl, by simp [outRunStep, outRetWire, hw]⟩
    | parallel n p a b =>
      by_cases hoa : o < K.outputCount a
      · refine OutReturns.map hOutLt (ih a (by simp [DagNode.children]) o (.parL n p :: ks) ho)
          (dagParLeft n p) ?_ (extra := 1) ?_ ?_ ?_
        · simp only [Dag.outDesc, hx, dagAppendOut, hoa, ↓reduceIte]
        · rw [hSteps, dagOutStepsStep]; omega
        · simp [outRunStep, ho, hx, hoa]
        · exact fun w _ hw => ⟨1, le_rfl, by simp [outRunStep, outRetWire, hw]⟩
      · refine OutReturns.map hOutLt
          (ih b (by simp [DagNode.children]) (o - K.outputCount a) (.parR n p (K.size a) :: ks)
            (by omega)) (fun w => Circuit.shiftCodeWire (n + p) (K.size a) (dagParRight n p w))
          ?_ (extra := 1) ?_ ?_ ?_
        · simp only [Dag.outDesc, hx, dagAppendOut, hoa, ↓reduceIte, Option.map_map]; rfl
        · rw [hSteps, dagOutStepsStep]; omega
        · simp [outRunStep, ho, hx, hoa]
        · exact fun w _ hw => ⟨1, le_rfl, by simp [outRunStep, outRetWire, hw]⟩
    | replicate n k c =>
      by_cases hrep : 0 < K.outputCount c ∧ o / K.outputCount c < k
      · refine OutReturns.map hOutLt
          (ih c (by simp [DagNode.children]) (o % K.outputCount c)
            (.rep n (K.size c) k (o / K.outputCount c) :: ks) ((Nat.mod_le _ _).trans ho))
          (Circuit.replicateWire n (K.size c) k (o / K.outputCount c)) ?_ (extra := 1) ?_ ?_ ?_
        · simp only [Dag.outDesc, hx, ite_eq_left hrep]
        · rw [hSteps, dagOutStepsStep]
        · simp [outRunStep, ho, hx, ite_eq_left hrep]
        · exact fun w _ hw => ⟨1, le_rfl, by simp [outRunStep, outRetWire, hw]⟩
      · refine OutReturns.done hOutLt (by rw [hSteps, dagOutStepsStep]; omega) ?_
        simp [outRunStep, ho, hx, hrep, Dag.outDesc, outRetOpt]
    | comp n d c =>
      have hc : c ∈ (DagNode.comp n d c : AugNode).children := by simp [DagNode.children]
      refine OutReturns.map hOutLt (ih d (by simp [DagNode.children]) o
        (.compC fuel c n (K.size c) (K.outputCount c) :: ks) ho)
        (dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c)) ?_
        (extra := dagOutSteps D c + 1) ?_ ?_ ?_
      · simp only [Dag.outDesc, hx]
      · rw [hSteps, dagOutStepsStep]; omega
      · simp [outRunStep, ho, hx]
      · exact fun w _ hw => run_comp_frame hD hK hcap (by have := hch c hc; omega)
          (fun v => ih c hc v ks) hw
    | balanced n op unit k fam =>
      have hopMem : op ∈ (DagNode.balanced n op unit k fam : AugNode).children := by
        simp [DagNode.children]
      have hunitMem : unit ∈ (DagNode.balanced n op unit k fam : AugNode).children := by
        simp [DagNode.children]
      rw [hSteps]; simp only [dagOutStepsStep]
      by_cases hk0 : k = 0
      · refine OutReturns.map hOutLt (ih unit hunitMem o ks ho) id
          ?_ (extra := 0) ?_ ?_ ?_
        · simp [Dag.outDesc, hx, hk0]
        · rw [ite_eq_left hk0]
        · simp [outRunStep, ho, hx, hk0]
        · exact fun _ _ _ => ⟨0, le_rfl, rfl⟩
      · by_cases hk1 : k ≤ 1
        · simp only [hk0, hk1, ↓reduceIte]
          have hbfPos : 1 ≤ dagBalFuel k := by unfold dagBalFuel; omega
          have heq : D.outDesc K (fuel + 1) i o = (DagCodeFamily.member fam 0).2[o]? := by
            simp only [Dag.outDesc, hx, hk0, ↓reduceIte]
            rw [show dagBalFuel k = (dagBalFuel k - 1) + 1 by omega, dagBalOut_succ,
              ite_eq_left hk1]
          refine OutReturns.done hOutLt le_rfl ?_
          simp [outRunStep, ho, hx, hk0, hk1, heq]
        · simp only [hk0, hk1, ↓reduceIte]
          have hbfPos : dagBalFuel k = (dagBalFuel k - 1) + 1 := by unfold dagBalFuel; omega
          refine OutReturns.map hOutLt
            (ih op hopMem o (.bal fuel i (dagBalFuel k - 1) 0 k :: ks) ho)
            (dagBalWire n fam (K.size op) (K.outputCount op) (D.outDesc K fuel op)
              (dagBalFuel k - 1) 0 k) ?_
            (extra := (dagBalFuel k - 1) * (dagOutSteps D op + 3) + 1) ?_ ?_ ?_
          · simp only [Dag.outDesc, hx, hk0, ↓reduceIte]
            conv_lhs => rw [hbfPos]
            rw [dagBalOut_succ, ite_eq_right hk1]
          · conv_rhs => rw [hbfPos, Nat.add_mul, Nat.one_mul]
            omega
          · simp [outRunStep, ho, hx, hk0, hk1]
          · intro w hopv _
            have hopLt : op < fuel := by have := hch op hopMem; omega
            rw [D.outDesc_eq hD hK fuel op hopLt o] at hopv
            have hwLt := (hB.1 op).2 w (List.mem_of_getElem? hopv)
            rw [(hB.2.2.2.2.2.1 i n op unit k fam hx).2.1] at hwLt
            have hpow : 2 * k ≤ 2 ^ ((dagBalFuel k - 1) + 1) := by
              rw [← hbfPos]; exact two_mul_le_two_pow_dagBalFuel k
            obtain ⟨s, hs, result, _⟩ := outRun_bal_eval hD hB hK hcap hx hiN hopLt
              (ih op hopMem) (dagBalFuel k - 1) 0 k (by omega) (by omega) hpow w ks hwLt
            exact ⟨s, hs, result⟩

/-- Exact agreement of `outDescBounded` with `Dag.outDesc` under `dagOutSteps D i ≤ steps`. -/
theorem outDescBounded_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {steps fuel i o : ℕ}
    (hi : i < fuel) (hiN : i < D.nodes.length) (hsteps : dagOutSteps D i ≤ steps) :
    outDescBounded D K steps fuel i o = some (D.outDesc K fuel i o) := by
  unfold outDescBounded outRun
  have h := outRun_eval hD hB hK (Nat.le_add_right (dagWireCap D K) o) fuel i hi hiN o []
    (Nat.le_add_left o (dagWireCap D K))
  cases hv : D.outDesc K fuel i o <;> rw [hv] at h <;>
    obtain ⟨s, hs, hrun⟩ := h <;> rw [iterate_add_of_fixed _ hrun rfl (hs.trans hsteps)]

private theorem outRetWire_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {wireCap w : γ → ℕ} {ks : γ → List OutCont}
    (hcap : ComputableInPolyTime wireCap encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hks : ComputableInPolyTime ks encIn (encList eOutCont)) :
    ComputableInPolyTime (fun z => outRetWire (wireCap z) (w z) (ks z)) encIn eOutState := by
  unfold outRetWire
  exact ite_decide (binary_le' hw hcap)
    (eOutState_ret_polyTime ((optionSome encNat).comp hw) hks)
    (const (encOut := eOutState) .fail)

private theorem outRetOpt_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {wireCap : γ → ℕ} {val : γ → Option ℕ} {ks : γ → List OutCont}
    (hcap : ComputableInPolyTime wireCap encIn encNat)
    (hval : ComputableInPolyTime val encIn (encOption encNat))
    (hks : ComputableInPolyTime ks encIn (encList eOutCont)) :
    ComputableInPolyTime (fun z => outRetOpt (wireCap z) (val z) (ks z)) encIn eOutState := by
  have h := optionElimPair hval
    (const (encOut := eOutState) (.ret none []))
    (outRetWire_polyTime (hcap.comp (fst encIn encNat)) (snd encIn encNat)
      (hks.comp (fst encIn encNat)))
  refine h.of_enc_eq fun z => ?_
  apply congrArg eOutState
  cases val z <;> rfl

private abbrev encOutCall :=
  encProd (encProd (encProd eAugDag eDagCache) encNat)
    (encProd encUnary (encProd encUnary (encProd encNat (encList eOutCont))))

-- Read the node descriptor and enter the appropriate child or return a result.
private theorem outRunStep_call_polyTime :
    ComputableInPolyTime (fun q : ((AugDag × DagCache) × ℕ) × (ℕ × ℕ × ℕ × List OutCont) =>
      let (fuel, i, o, ks) := q.2
      outRunStep q.1 (.call fuel i o ks))
      encOutCall eOutState := by
  poly_fields ⟨⟨⟨hD, hK⟩, hcap⟩, hfuel, hi, ho, hks⟩ from encOutCall
  have hf := unary_sub' hfuel (const 1)
  have hns := augDag_nodes_polyTime hD
  have hget := ComputableInPolyTime.getElem? (encA := eAugNode) hns hi
  have hbody := optionElimPair hget (const (encOut := eOutState) (.ret none []))
    ((eAugNodeData_elim_polyTime
      -- leaf
      (by
        poly_fields ⟨hp, _, hcd⟩ from encProd encOutCall (encProd encNat encCode)
        exact outRetOpt_polyTime (hcap.comp hp)
          (listGetElem?_binary (snd' hcd) (ho.comp hp)) (hks.comp hp))
      -- gen
      (by
        poly_fields ⟨hp, hpay⟩ from encProd encOutCall (encProd encNat (encProd eAugFamily encNat))
        have hmem := augFamily_memberCode_polyTime (fst' (snd' hpay)) (snd' (snd' hpay))
        exact outRetOpt_polyTime (hcap.comp hp)
          (listGetElem?_binary (snd' hmem) (ho.comp hp)) (hks.comp hp))
      -- comp
      (by
        poly_fields ⟨hp, hn, hd, hc⟩ from
          encProd encOutCall (encProd encNat (encProd encUnary encUnary))
        have hf' := hf.comp hp; have hK2 := hK.comp hp
        have hfr := eOutCont_compC_polyTime hf' hc hn
          (dagCache_size_polyTime hK2 hc) (dagCache_outputCount_polyTime hK2 hc)
        exact eOutState_call_polyTime hf' hd (ho.comp hp) (cons' hfr (hks.comp hp)))
      -- append
      (by
        poly_fields ⟨hp, hn, hc, hd⟩ from
          encProd encOutCall (encProd encNat (encProd encUnary encUnary))
        have hf' := hf.comp hp; have hK2 := hK.comp hp; have ho' := ho.comp hp
        have hoc := dagCache_outputCount_polyTime hK2 hc
        have hsc := dagCache_size_polyTime hK2 hc
        exact ite_decide (binary_lt' ho' hoc)
          (eOutState_call_polyTime hf' hc ho' (hks.comp hp))
          (eOutState_call_polyTime hf' hd (binary_sub' ho' hoc)
            (cons' (eOutCont_shift_polyTime hn hsc) (hks.comp hp))))
      -- replicate
      (by
        poly_fields ⟨hp, hn, hk, hc⟩ from
          encProd encOutCall (encProd encNat (encProd encNat encUnary))
        have hf' := hf.comp hp; have hK2 := hK.comp hp; have ho' := ho.comp hp
        have hoc := dagCache_outputCount_polyTime hK2 hc
        have hsc := dagCache_size_polyTime hK2 hc
        have hq' := binary_div' ho' hoc
        have hr' := binary_mod' ho' hoc
        exact (bool_and' (binary_lt' (const 0) hoc) (binary_lt' hq' hk)).ite
          (eOutState_call_polyTime hf' hc hr'
            (cons' (eOutCont_rep_polyTime hn hsc hk hq') (hks.comp hp)))
          (const (encOut := eOutState) (.ret none [])))
      -- parallel
      (by
        poly_fields ⟨hp, hn, hpp, ha', hb'⟩ from
          encProd encOutCall (encProd encNat (encProd encNat (encProd encUnary encUnary)))
        have hf' := hf.comp hp; have hK2 := hK.comp hp; have ho' := ho.comp hp
        have hoa := dagCache_outputCount_polyTime hK2 ha'
        have hsa := dagCache_size_polyTime hK2 ha'
        exact ite_decide (binary_lt' ho' hoa)
          (eOutState_call_polyTime hf' ha' ho'
            (cons' (eOutCont_parL_polyTime hn hpp) (hks.comp hp)))
          (eOutState_call_polyTime hf' hb' (binary_sub' ho' hoa)
            (cons' (eOutCont_parR_polyTime hn hpp hsa) (hks.comp hp))))
      -- wire
      (by
        poly_fields ⟨hp, _, hm, he⟩ from
          encProd encOutCall (encProd encNat (encProd encNat eWireExpr))
        have ho' := ho.comp hp
        exact ite_decide (binary_lt' ho' hm)
          (outRetWire_polyTime (hcap.comp hp) (wireExpr_eval_polyTime he ho') (hks.comp hp))
          (const (encOut := eOutState) (.ret none [])))
      -- subst
      (by
        poly_fields ⟨hp, hn, hm, hρ⟩ from
          encProd encOutCall (encProd encNat (encProd encNat eSubstExpr))
        have ho' := ho.comp hp
        have hev := substExpr_eval_polyTime hρ ho'
        have hdw := sumElimPair hev (snd _ encNat)
          ((snd _ encBool).ite (binary_add' (hn.comp (fst _ encBool)) (const 1))
            (hn.comp (fst _ encBool)))
        exact ite_decide (binary_lt' ho' hm)
          (outRetWire_polyTime (hcap.comp hp) hdw (hks.comp hp))
          (const (encOut := eOutState) (.ret none [])))
      -- pi
      (by
        let encB := encProd encOutCall (encProd encNat (encProd encNat eAugFamily))
        poly_fields ⟨hp, hn, hk, hfam⟩ from encB
        have ho' := ho.comp hp
        have htot := augFamily_outputSum_polyTime hfam hk
        have ht := dagLocate_polyTime hfam hk ho'
          (augFamily_outputSum_polyTime (fst eAugFamily encNat) (snd eAugFamily encNat))
        have hmem := augFamily_memberCode_polyTime hfam ht
        have hoOff := augFamily_outputSum_polyTime hfam ht
        have hsOff := augFamily_sizeSum_polyTime hfam ht
        have hgetO := listGetElem?_binary (snd' hmem) (binary_sub' ho' hoOff)
        have hmap := optionMapPair hgetO
          (shiftCodeWire_polyTime (hn.comp (fst encB encNat))
            (hsOff.comp (fst encB encNat)) (snd encB encNat))
        exact ite_decide (binary_lt' ho' htot)
          (outRetOpt_polyTime (hcap.comp hp) hmap (hks.comp hp))
          (const (encOut := eOutState) (.ret none [])))
      -- balanced
      (by
        poly_fields ⟨hp, _, hop, hunit, hk, hfam⟩ from
          encProd encOutCall
            (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat eAugFamily))))
        have hf' := hf.comp hp; have ho' := ho.comp hp; have hks' := hks.comp hp
        have hmem0 := augFamily_memberCode_polyTime hfam (const 0)
        have hbf := unary_sub' (dagBalFuel_polyTime hk) (const 1)
        exact ite_decide (binary_eq' hk (const 0))
          (eOutState_call_polyTime hf' hunit ho' hks')
          (ite_decide (binary_le' hk (const 1))
            (outRetOpt_polyTime (hcap.comp hp) (listGetElem?_binary (snd' hmem0) ho') hks')
            (eOutState_call_polyTime hf' hop ho'
              (cons' (eOutCont_bal_polyTime hf' (hi.comp hp) hbf (const 0) hk) hks'))))
      -- propagate
      (by
        poly_fields ⟨hp, hcnt⟩ from encProd encOutCall encNat
        have ho' := ho.comp hp
        have hv := binary_add' (binary_mul' (const 2) hcnt)
          (binary_mul' (const 2) (binary_add' ho' (const 1)))
        exact ite_decide (binary_lt' ho' hcnt)
          (outRetWire_polyTime (hcap.comp hp) hv (hks.comp hp))
          (const (encOut := eOutState) (.ret none [])))).comp
      ((fst encOutCall eAugNode).prod (augNodeToData_polyTime (snd encOutCall eAugNode))))
  have result := ite_decide (binary_le' ho hcap)
    (ite_decide (binary_eq' (unary_to_binary.comp hfuel) (const 0))
      (const (encOut := eOutState) (.ret none [])) hbody)
    (const (encOut := eOutState) .fail)
  refine result.of_enc_eq fun q => ?_
  apply congrArg eOutState
  rcases q with ⟨⟨⟨D, K⟩, wireCap⟩, fuel, i, o, ks⟩
  simp only [Function.comp_apply, outRunStep, Bool.and_eq_true, decide_eq_true_eq]
  cases fuel with
  | zero => simp
  | succ f =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases hnd : D.nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | subst n m ρ =>
        simp only [Option.elim_some, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
          Sum.elim_inl, Sum.elim_inr]
        unfold dagSubstWire
        cases ρ.eval o with
        | inl p => rfl
        | inr b => cases b <;> rfl
      | _ => rfl

private abbrev encOutRet :=
  encProd (encProd (encProd eAugDag eDagCache) encNat)
    (encProd (encOption encNat) (encList eOutCont))

-- Resume the top continuation with the result of the completed search.
private theorem outRunStep_ret_polyTime :
    ComputableInPolyTime (fun q : ((AugDag × DagCache) × ℕ) × (Option ℕ × List OutCont) =>
      let (val, ks) := q.2
      outRunStep q.1 (.ret val ks))
      encOutRet eOutState := by
  poly_fields ⟨⟨⟨hD, hK⟩, hcap⟩, hval, hks⟩ from encOutRet
  have result := optionElimPair hval (const (encOut := eOutState) (.ret none []))
    (by
      let encW := encProd encOutRet encNat
      poly_fields ⟨hr, hw⟩ from encW
      have hks' := hks.comp hr
      have hD2 := hD.comp hr; have hK2 := hK.comp hr; have hcap2 := hcap.comp hr
      have hempty := (listIsEmpty' eOutCont).comp hks'
      have hhd : ComputableInPolyTime
          (fun p => (p.1.2.2 : List OutCont).headD (.shift 0 0)) encW eOutCont :=
        (headD (encA := eOutCont) (encL := encList eOutCont) (.shift 0 0)).comp hks'
      have htl : ComputableInPolyTime
          (fun p => (p.1.2.2 : List OutCont).tail) encW (encList eOutCont) :=
        (listTail eOutCont).comp hks'
      have hpop := (eOutCont_elim_polyTime
        -- shift
        (by
          poly_fields ⟨hp, hpay⟩ from encProd encW (encProd encNat encNat)
          exact outRetWire_polyTime (hcap2.comp hp)
            (shiftCodeWire_polyTime (fst' hpay) (snd' hpay) (hw.comp hp)) (htl.comp hp))
        -- rep
        (by
          poly_fields ⟨hp, hpay⟩ from
            encProd encW (encProd encNat (encProd encNat (encProd encNat encNat)))
          exact outRetWire_polyTime (hcap2.comp hp)
            (replicateWire_polyTime (fst' hpay) (fst' (snd' hpay))
              (fst' (snd' (snd' hpay))) (snd' (snd' (snd' hpay))) (hw.comp hp))
            (htl.comp hp))
        -- parL
        (by
          poly_fields ⟨hp, hpay⟩ from encProd encW (encProd encNat encNat)
          exact outRetWire_polyTime (hcap2.comp hp)
            (dagParLeft_polyTime (fst' hpay) (snd' hpay) (hw.comp hp)) (htl.comp hp))
        -- parR
        (by
          poly_fields ⟨hp, hn, hpp, hsa⟩ from
            encProd encW (encProd encNat (encProd encNat encNat))
          exact outRetWire_polyTime (hcap2.comp hp)
            (shiftCodeWire_polyTime (binary_add' hn hpp) hsa
              (dagParRight_polyTime hn hpp (hw.comp hp)))
            (htl.comp hp))
        -- compC
        (by
          poly_fields ⟨hp, hf', hc, hn, hsc, hmc⟩ from
            encProd encW
              (encProd encUnary (encProd encUnary (encProd encNat (encProd encNat encNat))))
          have hw' := hw.comp hp; have hcap3 := hcap2.comp hp; have htl' := htl.comp hp
          exact ite_decide (binary_lt' hw' hmc)
            (ite_decide (binary_le' hw' hcap3)
              (eOutState_call_polyTime hf' hc hw' htl') (const (encOut := eOutState) .fail))
            (outRetWire_polyTime hcap3
              (binary_add' (binary_add' hn hsc) (binary_sub' hw' hmc)) htl'))
        -- bal
        (by
          let encB := encProd encW
            (encProd encUnary (encProd encUnary (encProd encUnary (encProd encNat encNat))))
          poly_fields ⟨hp, hf', hbn, hbf, hlo, hlen⟩ from encB
          have hD3 := hD2.comp hp; have hK3 := hK2.comp hp
          have hw' := hw.comp hp; have hcap3 := hcap2.comp hp; have htl' := htl.comp hp
          have hns3 := augDag_nodes_polyTime hD3
          have hgetB := listGetElem?_binary hns3 (unary_to_binary.comp hbn)
          exact optionElimPair hgetB (const (encOut := eOutState) .fail)
            ((eAugNodeData_elim_polyTime
              (const (encOut := eOutState) .fail) (const (encOut := eOutState) .fail)
              (const (encOut := eOutState) .fail) (const (encOut := eOutState) .fail)
              (const (encOut := eOutState) .fail) (const (encOut := eOutState) .fail)
              (const (encOut := eOutState) .fail) (const (encOut := eOutState) .fail)
              (const (encOut := eOutState) .fail)
              -- balanced
              (by
                let encBal := encProd encB
                  (encProd encNat (encProd encUnary (encProd encUnary
                    (encProd encNat eAugFamily))))
                poly_fields ⟨hpp, hn, hop, _, _, hfam⟩ from encBal
                have hK4 := hK3.comp hpp; have hw4 := hw'.comp hpp
                have hcap4 := hcap3.comp hpp; have htl4 := htl'.comp hpp
                have hf4 := hf'.comp hpp; have hbn4 := hbn.comp hpp
                have hbf4 := hbf.comp hpp; have hlo4 := hlo.comp hpp
                have hlen4 := hlen.comp hpp
                have hsop := dagCache_size_polyTime hK4 hop
                have hoop := dagCache_outputCount_polyTime hK4 hop
                have hh := binary_div' hlen4 (const 2)
                have hloR := binary_add' hlo4 hh
                have hlenR := binary_sub' hlen4 hh
                have hsL := dagBalSize_polyTime hsop hfam hlo4 hh
                have hsR := dagBalSize_polyTime hsop hfam hloR hlenR
                have hoL := dagBalOutputs_polyTime hoop hfam hlo4 hh
                have hoR := dagBalOutputs_polyTime hoop hfam hloR hlenR
                have hbf' := unary_sub' hbf4 (const 1)
                have hmemL := augFamily_memberCode_polyTime hfam hlo4
                have hmemR := augFamily_memberCode_polyTime hfam hloR
                have hvalL := (optionGetD encNat).comp
                  ((listGetElem?_binary (snd' hmemL) hw4).prod (const 0))
                have hgetR := listGetElem?_binary (snd' hmemR) (binary_sub' hw4 hoL)
                have hmapR := optionMapPair hgetR
                  (shiftCodeWire_polyTime (hn.comp (fst encBal encNat))
                    (hsL.comp (fst encBal encNat)) (snd encBal encNat))
                have hvalR := (optionGetD encNat).comp (hmapR.prod (const 0))
                have hbrL := ite_decide (binary_eq' (unary_to_binary.comp hbf4) (const 0))
                  (eOutState_ret_polyTime (const (some 0)) htl4)
                  (ite_decide (binary_le' hh (const 1))
                    (outRetWire_polyTime hcap4 hvalL htl4)
                    (ite_decide (binary_le' hw4 hcap4)
                      (eOutState_call_polyTime hf4 hop hw4
                        (cons' (eOutCont_bal_polyTime hf4 hbn4 hbf' hlo4 hh) htl4))
                      (const (encOut := eOutState) .fail)))
                have hbrR := ite_decide (binary_eq' (unary_to_binary.comp hbf4) (const 0))
                  (eOutState_ret_polyTime (const (some 0)) htl4)
                  (ite_decide (binary_le' hlenR (const 1))
                    (outRetWire_polyTime hcap4 hvalR htl4)
                    ((bool_and' (binary_le' hsL hcap4)
                        (binary_le' (binary_sub' hw4 hoL) hcap4)).ite
                      (eOutState_call_polyTime hf4 hop (binary_sub' hw4 hoL)
                        (cons' (eOutCont_bal_polyTime hf4 hbn4 hbf' hloR hlenR)
                          (cons' (eOutCont_shift_polyTime hn hsL) htl4)))
                      (const (encOut := eOutState) .fail)))
                exact ite_decide (binary_lt' hw4 (binary_add' hoL hoR))
                  (ite_decide (binary_lt' hw4 hoL) hbrL hbrR)
                  (outRetWire_polyTime hcap4
                    (binary_add' (binary_add' hn (binary_add' hsL hsR))
                      (binary_sub' hw4 (binary_add' hoL hoR))) htl4))
              (const (encOut := eOutState) .fail)).comp
              ((fst encB eAugNode).prod (augNodeToData_polyTime (snd encB eAugNode)))))).comp
        (id'.prod hhd)
      exact hempty.ite
        (eOutState_ret_polyTime ((optionSome encNat).comp hw) (const [])) hpop)
  refine result.of_enc_eq fun q => ?_
  apply congrArg eOutState
  rcases q with ⟨⟨⟨D, K⟩, wireCap⟩, val, ks⟩
  simp only [Function.comp_apply, outRunStep]
  cases val with
  | none => rfl
  | some w =>
    cases ks with
    | nil => simp
    | cons k rest =>
      simp only [Option.elim_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons]
      cases k with
      | bal f balNode bf lo len =>
        simp only [eOutCont_elim, eOutCont_toSum, Sum.elim_inr]
        cases D.nodes[balNode]? with
        | none => rfl
        | some nd =>
          cases nd with
          | balanced n op unit k' fam =>
            simp only [Option.elim_some, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
              Sum.elim_inr, Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq]
            cases bf with
            | zero => simp
            | succ bf' =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              rfl
          | _ => rfl
      | _ => rfl

private theorem outRunStep_polyTime :
    ComputableInPolyTime (fun q : ((AugDag × DagCache) × ℕ) × OutState => outRunStep q.1 q.2)
      (encProd (encProd (encProd eAugDag eDagCache) encNat) eOutState) eOutState := by
  have h := eOutState_elim_polyTime outRunStep_call_polyTime outRunStep_ret_polyTime
    (const (encOut := eOutState) .fail)
  exact h.of_enc_eq fun q => by
    apply congrArg eOutState
    rcases q with ⟨par, st⟩
    cases st <;> simp [eOutState_elim, eOutState_toSum]
    rfl

/-- Size invariant for a single `OutCont` frame. -/
def outContOk (U B : ℕ) : OutCont → Prop
  | .shift n off => n.size ≤ B ∧ off.size ≤ B
  | .rep n sc k q => n.size ≤ B ∧ sc.size ≤ B ∧ k.size ≤ B ∧ q.size ≤ B
  | .parL n p => n.size ≤ B ∧ p.size ≤ B
  | .parR n p sa => n.size ≤ B ∧ p.size ≤ B ∧ sa.size ≤ B
  | .compC f c n sc mc => f ≤ U ∧ c ≤ U ∧ n.size ≤ B ∧ sc.size ≤ B ∧ mc.size ≤ B
  | .bal f bn bf lo len => f ≤ U ∧ bn ≤ U ∧ bf ≤ U ∧ (lo + len).size ≤ B

theorem length_eOutCont_le {U B : ℕ} {k : OutCont} (hk : outContOk U B k) :
    (eOutCont k).length ≤ 10 * U + 20 * B + 20 := by
  cases k <;>
    simp only [outContOk, eOutCont_apply, eOutCont_toSum, encSum_inr, encSum_inl,
      List.length_cons, length_encProd, encUnary_apply, List.length_replicate,
      length_encNat_eq_size] at hk ⊢
  case' bal f bn bf lo len =>
    have hlo : lo.size ≤ B := (Nat.size_le_size (Nat.le_add_right lo len)).trans hk.2.2.2
    have hlen : len.size ≤ B := (Nat.size_le_size (Nat.le_add_left len lo)).trans hk.2.2.2
  all_goals omega

/-- Size invariant for an `OutState`. -/
def outStateOk (L U B : ℕ) : OutState → Prop
  | .fail => True
  | .call f i o ks => f ≤ U ∧ i ≤ U ∧ o.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .ret none ks => ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .ret (some w) ks => w.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k

private theorem outContOk.cons {ks : List OutCont} {k : OutCont} {L U B : ℕ}
    (hlen : ks.length < L) (hks : ∀ c ∈ ks, outContOk U B c) (hk : outContOk U B k) :
    (k :: ks).length ≤ L ∧ ∀ c ∈ k :: ks, outContOk U B c :=
  ⟨hlen, List.forall_mem_cons.mpr ⟨hk, hks⟩⟩

private theorem outRunStep_ok (D : AugDag) (K : DagCache) (wireCap : ℕ) {L U B : ℕ}
    (hU : (encList eAugNode D.nodes).length + 4 ≤ U)
    (hB : (encList eAugNode D.nodes).length + (eDagCache K).length + wireCap.size + 4 ≤ B)
    {st : OutState} (hok : outStateOk L U B st) :
    outStateOk (L + 2) U B (outRunStep ((D, K), wireCap) st) := by
  have hRetOk : ∀ w ks, ks.length ≤ L + 2 → (∀ k ∈ ks, outContOk U B k) →
      outStateOk (L + 2) U B (outRetWire wireCap w ks) := fun w ks hl hks => by
    unfold outRetWire
    split_ifs with hle
    · exact ⟨(Nat.size_le_size hle).trans (by omega), hl, hks⟩
    · trivial
  have hRetOptOk : ∀ val ks, ks.length ≤ L + 2 → (∀ k ∈ ks, outContOk U B k) →
      outStateOk (L + 2) U B (outRetOpt wireCap val ks) := fun val ks hl hks => by
    cases val with
    | none => exact ⟨by simp, by simp⟩
    | some w => exact hRetOk w ks hl hks
  cases st with
  | fail => trivial
  | ret val ks =>
    cases val with
    | none => exact ⟨by simp, by simp⟩
    | some w =>
      obtain ⟨hw, hlen, hks⟩ := hok
      cases ks with
      | nil => exact ⟨hw, by simp, by simp⟩
      | cons k rest =>
        obtain ⟨hk, hrest⟩ := List.forall_mem_cons.mp hks
        rw [List.length_cons] at hlen
        have hrl : rest.length ≤ L + 2 := by omega
        cases k with
        | shift | rep | parL | parR => exact hRetOk _ rest hrl hrest
        | compC f c n sc mc =>
          dsimp only [outRunStep, Function.comp_apply]
          split_ifs with h1 h2
          · exact ⟨hk.1, hk.2.1, (Nat.size_le_size h2).trans (by omega), hrl, hrest⟩
          · trivial
          · exact hRetOk _ rest hrl hrest
        | bal f bn bf lo len =>
          dsimp only [outRunStep, Function.comp_apply]
          cases hnd : D.nodes[bn]? with
          | none => trivial
          | some nd =>
            have hfields := (payload_le_length_eAugNode _).trans
              (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd))
            cases nd with
            | balanced n op unit k' fam =>
              dsimp only at hfields
              dsimp only
              obtain ⟨hf', hbn', hbf', hll'⟩ := hk
              by_cases h1 : w < dagBalOutputs (K.outputCount op) fam lo (len / 2) +
                  dagBalOutputs (K.outputCount op) fam (lo + len / 2) (len - len / 2)
              · simp only [h1, ↓reduceIte]
                by_cases h2 : w < dagBalOutputs (K.outputCount op) fam lo (len / 2)
                · simp only [h2, ↓reduceIte]
                  cases bf with
                  | zero => exact ⟨by simp, hrl, hrest⟩
                  | succ bf' =>
                    dsimp only
                    split_ifs with h3 h4
                    · exact hRetOk _ rest hrl hrest
                    · refine ⟨hf', by omega, (Nat.size_le_size h4).trans (by omega),
                        outContOk.cons (by omega) hrest ?_⟩
                      exact ⟨hf', hbn', by omega,
                        (Nat.size_le_size (Nat.add_le_add_left (Nat.div_le_self len 2) lo)).trans
                          hll'⟩
                    · trivial
                · simp only [h2, ↓reduceIte]
                  cases bf with
                  | zero => exact ⟨by simp, hrl, hrest⟩
                  | succ bf' =>
                    dsimp only
                    split_ifs with h3 h4
                    · exact hRetOk _ rest hrl hrest
                    · refine ⟨hf', by omega, (Nat.size_le_size h4.2).trans (by omega),
                        by simp; omega,
                        List.forall_mem_cons.mpr ⟨?_,
                          List.forall_mem_cons.mpr ⟨?_, hrest⟩⟩⟩
                      · have hsum : lo + len / 2 + (len - len / 2) = lo + len := by omega
                        exact ⟨hf', hbn', by omega, by rw [hsum]; exact hll'⟩
                      · exact ⟨by omega, (Nat.size_le_size h4.1).trans (by omega)⟩
                    · trivial
              · simp only [h1, ↓reduceIte]; exact hRetOk _ rest hrl hrest
            | _ => trivial
  | call fuel i o ks =>
    obtain ⟨hf, hi, ho, hlen, hks⟩ := hok
    have hkl : ks.length ≤ L + 2 := by omega
    dsimp only [outRunStep, Function.comp_apply]
    by_cases hoCap : o ≤ wireCap
    · simp only [hoCap, ↓reduceIte]
      cases fuel with
      | zero => exact ⟨by simp, by simp⟩
      | succ f =>
        dsimp only
        cases hnd : D.nodes[i]? with
        | none => exact ⟨by simp, by simp⟩
        | some nd =>
          have hfields := (payload_le_length_eAugNode _).trans
            (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd))
          cases nd with
          | leaf | gen => exact hRetOptOk _ ks hkl hks
          | wire | subst | propagate =>
            dsimp only
            split_ifs
            · exact hRetOk _ ks hkl hks
            · exact ⟨by simp, by simp⟩
          | pi n k fam =>
            dsimp only; split_ifs
            · exact hRetOptOk _ ks hkl hks
            · exact ⟨by simp, by simp⟩
          | comp n d c =>
            dsimp only at hfields
            have hsc := size_dagCache_size_le K c
            have hoc := size_dagCache_outputCount_le K c
            refine ⟨by omega, by omega, ho, outContOk.cons (by omega) hks ?_⟩
            exact ⟨by omega, by omega, by omega, by omega, by omega⟩
          | append n c d =>
            dsimp only at hfields
            have hsc := size_dagCache_size_le K c
            dsimp only
            split_ifs
            · exact ⟨by omega, by omega, ho, hkl, hks⟩
            · refine ⟨by omega, by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans ho,
                outContOk.cons (by omega) hks ?_⟩
              exact ⟨by omega, by omega⟩
          | replicate n k c =>
            dsimp only at hfields
            have hsc := size_dagCache_size_le K c
            dsimp only
            split_ifs
            · refine ⟨by omega, by omega, (Nat.size_le_size (Nat.mod_le _ _)).trans ho,
                outContOk.cons (by omega) hks ?_⟩
              exact ⟨by omega, by omega, by omega,
                  (Nat.size_le_size (Nat.div_le_self _ _)).trans ho⟩
            · exact ⟨by simp, by simp⟩
          | parallel n p a b =>
            dsimp only at hfields
            have hsa := size_dagCache_size_le K a
            dsimp only
            split_ifs
            · refine ⟨by omega, by omega, ho, outContOk.cons (by omega) hks ?_⟩
              exact ⟨by omega, by omega⟩
            · refine ⟨by omega, by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans ho,
                outContOk.cons (by omega) hks ?_⟩
              exact ⟨by omega, by omega, by omega⟩
          | balanced n op unit k fam =>
            dsimp only at hfields
            have hbf := dagBalFuel_le_size_add_two k
            dsimp only
            split_ifs
            · exact ⟨by omega, by omega, ho, hkl, hks⟩
            · exact hRetOptOk _ ks hkl hks
            · refine ⟨by omega, by omega, ho, outContOk.cons (by omega) hks ?_⟩
              exact ⟨by omega, hi, by omega,
                  by simpa only [Nat.zero_add] using (by omega : k.size ≤ B)⟩
    · simp only [hoCap, ↓reduceIte]; trivial

private theorem outContOk_mono {U U' B B' : ℕ} (hU : U ≤ U') (hB : B ≤ B') {k : OutCont}
    (hk : outContOk U B k) : outContOk U' B' k := by
  cases k <;> simp only [outContOk] at hk ⊢ <;> omega

private theorem outContOk_of_enc (k : OutCont) :
    outContOk (eOutCont k).length ((eOutCont k).length + 1) k := by
  cases k <;>
    simp only [outContOk, eOutCont_apply, eOutCont_toSum, encSum_inl, encSum_inr,
      List.length_cons, length_encProd, length_encNat_eq_size, encUnary_apply,
      List.length_replicate]
  case' bal f bn bf lo len => have := size_add_le_max lo len
  all_goals omega

private theorem mem_eOutCont_le_encList {ks : List OutCont} {k : OutCont} (hk : k ∈ ks) :
    (eOutCont k).length ≤ (encList eOutCont ks).length := by
  exact length_le_encList_of_mem eOutCont hk

private theorem outStateOk_of_enc {U B : ℕ} (st : OutState)
    (hU : (eOutState st).length ≤ U) (hB : (eOutState st).length + 1 ≤ B) :
    outStateOk (eOutState st).length U B st := by
  have stack (ks : List OutCont) {L : ℕ} (hl : (encList eOutCont ks).length ≤ L)
      (hu : L ≤ U) (hb : L + 1 ≤ B) : ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k := by
    refine ⟨(list_length_le_encList eOutCont ks).trans hl, fun k hk => ?_⟩
    have hkl := (mem_eOutCont_le_encList hk).trans hl
    exact outContOk_mono (hkl.trans hu) (by omega) (outContOk_of_enc k)
  cases st with
  | fail => trivial
  | call f i o ks =>
    refine ⟨?_, ?_, ?_, stack ks ?_ hU hB⟩ <;>
      simp only [eOutState_apply, eOutState_toSum, encSum_inl, List.length_cons, length_encProd,
        encUnary_apply, List.length_replicate, length_encNat_eq_size] at hU hB ⊢ <;>
      omega
  | ret val ks =>
    cases val with
    | none =>
      refine stack ks ?_ hU hB
      enc_len [eOutState_apply, eOutState_toSum, encOption_none]
    | some w =>
      refine ⟨?_, stack ks ?_ hU hB⟩ <;>
        enc_len [eOutState_apply, eOutState_toSum, encOption_some, length_encNat_eq_size] at hB ⊢

private theorem length_outConts_le {ks : List OutCont} {L U B : ℕ}
    (hlen : ks.length ≤ L) (hmem : ∀ k ∈ ks, outContOk U B k) :
    (encList eOutCont ks).length ≤ L * (20 * U + 40 * B + 41) := by
  have h := length_encList_le_of_forall eOutCont ks (10 * U + 20 * B + 20)
    (fun k hk => length_eOutCont_le (hmem k hk))
  exact h.trans (Nat.mul_le_mul hlen (by omega))

private theorem length_eOutState_le {L U B : ℕ} {st : OutState} (hok : outStateOk L U B st) :
    (eOutState st).length ≤ 6 * U + 6 * B + L * (20 * U + 40 * B + 41) + 12 := by
  cases st with
  | fail =>
    enc_len [eOutState_apply, eOutState_toSum, encUnit_apply]
  | call f i o ks =>
    obtain ⟨hf, hi, ho, hlen, hmem⟩ := hok
    have hks := length_outConts_le hlen hmem
    enc_len [eOutState_apply, eOutState_toSum, length_encNat_eq_size]
  | ret val ks =>
    cases val with
    | none =>
      have hks := length_outConts_le hok.1 hok.2
      enc_len [eOutState_apply, eOutState_toSum, encOption_none]
    | some w =>
      obtain ⟨hw, hlen, hmem⟩ := hok
      have hks := length_outConts_le hlen hmem
      enc_len [eOutState_apply, eOutState_toSum, encOption_some, length_encNat_eq_size]

/-- Polynomial-time computability of the bounded-step `OutState` machine for any poly-time initial
state `st0`, unary step budget `steps`, and binary `wireCap`. -/
theorem outRun_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {wireCap steps : γ → ℕ} {st0 : γ → OutState}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hcap : ComputableInPolyTime wireCap encIn encNat)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hst0 : ComputableInPolyTime st0 encIn eOutState) :
    ComputableInPolyTime (fun x => outRun (D x) (K x) (wireCap x) (steps x) (st0 x))
      encIn eOutState := by
  let U : γ → ℕ := fun x => (encList eAugNode (D x).nodes).length + (eOutState (st0 x)).length + 4
  let B : γ → ℕ := fun x =>
    (encList eAugNode (D x).nodes).length + (eDagCache (K x)).length + (wireCap x).size +
      (eOutState (st0 x)).length + 4
  let L0 : γ → ℕ := fun x => (eOutState (st0 x)).length
  exact (iterateWith_spec
    (step := fun p st => outRunStep p st)
    ((hD.prod hK).prod hcap) hsteps hst0 outRunStep_polyTime
    (fun x s st => outStateOk (L0 x + 2 * s) (U x) (B x) st)
    (fun x => by
      simpa only [Nat.mul_zero, Nat.add_zero] using
        outStateOk_of_enc (st0 x) (by dsimp only [U]; omega) (by dsimp only [B]; omega))
    (fun x s st _ hok => by
      have hstep := outRunStep_ok (D x) (K x) (wireCap x) (by dsimp only [U]; omega)
        (by dsimp only [B]; omega) hok
      have heq : L0 x + 2 * s + 2 = L0 x + 2 * (s + 1) := by omega
      rwa [heq] at hstep)
    (size := fun x =>
      6 * U x + 6 * B x + (L0 x + 2 * steps x) * (20 * U x + 40 * B x + 41) + 12)
    (by
      have hstPB : PolyBounded (fun x => (encIn x).length) L0 := hst0.polyBounded_length
      have hstP := hsteps.polyBounded
      have hcapPB := (binary_size.comp hcap).polyBounded
      have hUPB : PolyBounded (fun x => (encIn x).length) U :=
        ((augDag_nodes_polyTime hD).polyBounded_length.add hstPB).add (PolyBounded.const 4)
      have hBPB : PolyBounded (fun x => (encIn x).length) B :=
        ((((augDag_nodes_polyTime hD).polyBounded_length.add hK.polyBounded_length).add
          hcapPB).add hstPB).add (PolyBounded.const 4)
      exact ((((PolyBounded.const 6).mul hUPB).add ((PolyBounded.const 6).mul hBPB)).add
        ((hstPB.add ((PolyBounded.const 2).mul hstP)).mul
          ((((PolyBounded.const 20).mul hUPB).add ((PolyBounded.const 40).mul hBPB)).add
            (PolyBounded.const 41)))).add (PolyBounded.const 12))
    (fun x s st hs hok => by
      have hle := length_eOutState_le hok
      have hmul : (L0 x + 2 * s) * (20 * U x + 40 * B x + 41) ≤
          (L0 x + 2 * steps x) * (20 * U x + 40 * B x + 41) :=
        Nat.mul_le_mul_right _ (by omega)
      omega)).1

/-- Polynomial-time computability of `outDescBounded` in unary `steps`, `fuel`, `i` and binary
`o`. -/
theorem outDescBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {steps fuel i o : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (ho : ComputableInPolyTime o encIn encNat) :
    ComputableInPolyTime (fun x => outDescBounded (D x) (K x) (steps x) (fuel x) (i x) (o x))
      encIn (encOption (encOption encNat)) := by
  have hcap := binary_add' (dagWireCap_polyTime hD hK) ho
  have hst0 := eOutState_call_polyTime hfuel hi ho (const (encOut := encList eOutCont) [])
  have hrun := outRun_polyTime hD hK hcap hsteps hst0
  have hres := (eOutState_elim_polyTime
    (const (encOut := encOption (encOption encNat)) none)
    (by
      have hp := snd encIn (encProd (encOption encNat) (encList eOutCont))
      exact ((listIsEmpty' eOutCont).comp (snd' hp)).ite
        ((optionSome (encOption encNat)).comp (fst' hp))
        (const none))
    (const none)).comp (id'.prod hrun)
  refine hres.of_enc_eq fun x => ?_
  apply congrArg (encOption (encOption encNat))
  dsimp only [Function.comp_apply, outDescBounded]
  cases outRun (D x) (K x) (dagWireCap (D x) (K x) + o x) (steps x) (.call (fuel x) (i x) (o x) [])
    with
  | fail => rfl
  | call _ _ _ _ => rfl
  | ret val ks =>
    cases ks with
    | nil => simp [eOutState_elim, eOutState_toSum]
    | cons _ _ => simp [eOutState_elim, eOutState_toSum]

end OutDescBounded

/-! ### Section 4: Bounded-step gate descent `gateDescBounded` -/

section GateDescBounded

/-- Parameter bundle for balanced-node gate halving: `((n, sop, fam), (f, balNode))`. -/
abbrev BalGatePar := (ℕ × ℕ × AugFamily) × (ℕ × ℕ)

/-- Encoding of `BalGatePar`: `n`, `sop` binary, `fam` as `eAugFamily`, `f`, `balNode` unary. -/
def eBalGatePar : BalGatePar ↪ List Bool :=
  encProd (encProd encNat (encProd encNat eAugFamily)) (encProd encUnary encUnary)

/-- State of balanced-node gate halving: either an active interval `(bf, lo, len, g, ks)`, or a
terminal result `((lo, g) ⊕ g_op, ks)`. -/
abbrev BalGateState :=
  (ℕ × ℕ × ℕ × ℕ × List OutCont) ⊕ (((ℕ × ℕ) ⊕ ℕ) × List OutCont)

/-- Encoding of `BalGateState`. -/
def eBalGateState : BalGateState ↪ List Bool :=
  encSum
    (encProd encUnary (encProd encNat (encProd encNat (encProd encNat (encList eOutCont)))))
    (encProd (encSum (encProd encNat encNat) encNat) (encList eOutCont))

/-- One halving step of balanced-node gate descent. -/
def balGateStep (par : BalGatePar) (st : BalGateState) : BalGateState :=
  let n := (Prod.fst ∘ Prod.fst) par
  let sop := (Prod.fst ∘ Prod.snd ∘ Prod.fst) par
  let fam := (Prod.snd ∘ Prod.snd ∘ Prod.fst) par
  let f := (Prod.fst ∘ Prod.snd) par
  let balNode := (Prod.snd ∘ Prod.snd) par
  match st with
  | .inr done => .inr done
  | .inl (0, _, _, _, _) => .inr (.inl (0, 0), [])
  | .inl (bf' + 1, lo, len, g, ks) =>
    if len ≤ 1 then .inr (.inl (lo, g), ks)
    else
      let h := len / 2
      let sL := dagBalSize sop fam lo h
      let sR := dagBalSize sop fam (lo + h) (len - h)
      if g < sL + sR then
        if g < sL then .inl (bf', lo, h, g, ks)
        else .inl (bf', lo + h, len - h, g - sL, .shift n sL :: ks)
      else .inr (.inr (g - (sL + sR)), .bal f balNode bf' lo len :: ks)

/-- Run `balGateStep` for `bf` steps from `(bf, lo, len, g, ks)`. -/
def balGateRun (n sop : ℕ) (fam : AugFamily) (f balNode bf lo len g : ℕ) (ks : List OutCont) :
    ((ℕ × ℕ) ⊕ ℕ) × List OutCont :=
  match (balGateStep ((n, sop, fam), (f, balNode)))^[bf] (.inl (bf, lo, len, g, ks)) with
  | .inr res => res
  | .inl _ => (.inl (0, 0), [])

/-- Leaf-gate lookup after `gateDescRun` finishes descending. -/
def gateLeafLookup (D : AugDag) (i sub g : ℕ) : Option (Circuits.Boolean.Op × List ℕ) :=
  match D.nodes[i]? with
  | some (.leaf _ cd) => cd.1[g]?
  | some (.gen _ fam t) => (DagCodeFamily.member fam t).1[g]?
  | some (.subst ..) =>
    ([(.const false, []), (.const true, [])] : List (Circuits.Boolean.Op × List ℕ))[g]?
  | some (.pi _ _ fam) => (DagCodeFamily.member fam sub).1[g]?
  | some (.balanced _ _ _ _ fam) => (DagCodeFamily.member fam sub).1[g]?
  | some (.propagate count) =>
    if g = 0 then some (.const false, [])
    else if g < 1 + 2 * count then
      let j := (g - 1) / 2
      if (g - 1) % 2 = 0 then some (.and, [count + j, 2 * count + 2 * j])
      else some (.or, [j, 2 * count + 2 * j + 1])
    else none
  | _ => none

/-- State of gate descent: either an active call `(fuel, i, g, ks)` or a terminal leaf target
`(Option (il, sub, gl), ks)`. -/
abbrev GateDescState :=
  (ℕ × ℕ × ℕ × List OutCont) ⊕ (Option (ℕ × ℕ × ℕ) × List OutCont)

/-- Encoding of `GateDescState`. -/
def eGateDescState : GateDescState ↪ List Bool :=
  encSum
    (encProd encUnary (encProd encUnary (encProd encNat (encList eOutCont))))
    (encProd (encOption (encProd encUnary (encProd encNat encNat))) (encList eOutCont))

/-- One step of `GateDescState` descent. -/
def gateDescStep (par : AugDag × DagCache) (st : GateDescState) : GateDescState :=
  let D := par.1
  let K := par.2
  match st with
  | .inr done => .inr done
  | .inl (0, _, _, _) => .inr (none, [])
  | .inl (f + 1, i, g, ks) =>
    match D.nodes[i]? with
    | none => .inr (none, [])
    | some (.leaf ..) => .inr (some (i, 0, g), ks)
    | some (.gen ..) => .inr (some (i, 0, g), ks)
    | some (.wire ..) => .inr (none, [])
    | some (.subst ..) => .inr (some (i, 0, g), ks)
    | some (.propagate ..) => .inr (some (i, 0, g), ks)
    | some (.pi n k fam) =>
      if g < memberSizeSum fam k then
        let t := dagLocate (memberSizeSum fam) k g
        .inr (some (i, t, g - memberSizeSum fam t), .shift n (memberSizeSum fam t) :: ks)
      else .inr (none, [])
    | some (.comp n d c) =>
      if g < K.size c then .inl (f, c, g, ks)
      else .inl (f, d, g - K.size c, .compC f c n (K.size c) (K.outputCount c) :: ks)
    | some (.append n c d) =>
      if g < K.size c then .inl (f, c, g, ks)
      else .inl (f, d, g - K.size c, .shift n (K.size c) :: ks)
    | some (.replicate n k c) =>
      if 0 < K.size c ∧ g / K.size c < k then
        .inl (f, c, g % K.size c, .rep n (K.size c) k (g / K.size c) :: ks)
      else .inr (none, [])
    | some (.parallel n p a b) =>
      if g < K.size a then .inl (f, a, g, .parL n p :: ks)
      else .inl (f, b, g - K.size a, .parR n p (K.size a) :: ks)
    | some (.balanced n op unit k fam) =>
      if k = 0 then .inl (f, unit, g, ks)
      else
        match balGateRun n (K.size op) fam f i (dagBalFuel k) 0 k g ks with
        | (.inl (lo', g'), ks') => .inr (some (i, lo', g'), ks')
        | (.inr g', ks') => .inl (f, op, g', ks')

/-- Extract the wire produced by `outRun` (defaulting to `0` on non-terminal states). -/
def outRetGet : OutState → ℕ
  | .ret (some w) [] => w
  | _ => 0

/-- Bounded-step gate descent: descends to the leaf gate via `gateDescStep` and relabels each
argument wire via `outRun` with step budget `steps`. -/
def gateDescBounded (D : AugDag) (K : DagCache) (steps fuel i g : ℕ) :
    Option (Circuits.Boolean.Op × List ℕ) :=
  match (gateDescStep (D, K))^[fuel] (.inl (fuel, i, g, [])) with
  | .inr (some (il, sub, gl), ks) =>
    (gateLeafLookup D il sub gl).map fun gate =>
      (gate.1, gate.2.map fun w =>
        outRetGet (outRun D K (dagWireCap D K) steps (.ret (some w) ks)))
  | _ => none

private theorem balGateStep_inr (par : BalGatePar) (res : ((ℕ × ℕ) ⊕ ℕ) × List OutCont) :
    ∀ s, (balGateStep par)^[s] (.inr res) = .inr res
  | 0 => rfl
  | s + 1 => by
    rw [Function.iterate_succ_apply]; exact balGateStep_inr par res s

private theorem gateDescStep_inr (par : AugDag × DagCache)
    (res : Option (ℕ × ℕ × ℕ) × List OutCont) :
    ∀ s, (gateDescStep par)^[s] (.inr res) = .inr res
  | 0 => rfl
  | s + 1 => by
    rw [Function.iterate_succ_apply]; exact gateDescStep_inr par res s

private theorem dagRelabel_comp (f g : ℕ → ℕ) (gate : Circuits.Boolean.Op × List ℕ) :
    dagRelabel f (dagRelabel g gate) = dagRelabel (fun w => f (g w)) gate := by
  rcases gate with ⟨op, ws⟩
  simp [dagRelabel, List.map_map, Function.comp_def]

private theorem codeBounded_gate_arg {n : ℕ} {cd : List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hcb : CodeBounded n cd) {gate : Circuits.Boolean.Op × List ℕ} (hg : gate ∈ cd.1)
    {w : ℕ} (hw : w ∈ gate.2) : w < n + cd.1.length :=
  hcb.1 w (List.mem_flatMap.2 ⟨gate, hg, hw⟩)

private theorem dagRelabel_id (gate : Circuits.Boolean.Op × List ℕ) :
    dagRelabel id gate = gate := by
  rcases gate with ⟨op, ws⟩
  simp [dagRelabel]

private theorem balGateRun_spec {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {wireCap : ℕ} (hcap : dagWireCap D K ≤ wireCap)
    {f balNode n op unit k : ℕ} {fam : AugFamily}
    (hbal : D.nodes[balNode]? = some (.balanced n op unit k fam))
    (hbalLt : balNode < D.nodes.length) (hopLt : op < f)
    (hOpEval : ∀ o ks, o ≤ wireCap →
      match D.outDesc K f op o with
      | some w =>
        ∃ s ≤ dagOutSteps D op,
          (outRunStep ((D, K), wireCap))^[s] (.call f op o ks) = .ret (some w) ks
      | none =>
        ∃ s ≤ dagOutSteps D op,
          (outRunStep ((D, K), wireCap))^[s] (.call f op o ks) = .ret none []) :
    ∀ bf lo len, 1 ≤ len → lo + len ≤ k → 2 * len ≤ 2 ^ bf → ∀ g ks,
      match balGateRun n (K.size op) fam f balNode bf lo len g ks with
      | (.inl (lo', g'), ks') =>
        lo' < k ∧ ∃ fW : ℕ → ℕ,
          dagBalGate n fam (K.size op) (K.outputCount op) (D.gateDesc K f op)
            (D.outDesc K f op) bf lo len g =
            ((DagCodeFamily.member fam lo').1[g']?).map (dagRelabel fW) ∧
          ∀ w, w < n + (DagCodeFamily.member fam lo').1.length →
            ∃ s ≤ (if len ≤ 1 then 0 else bf),
              (outRunStep ((D, K), wireCap))^[s] (.ret (some w) ks') = .ret (some (fW w)) ks ∧
              fW w < n + dagBalSize (K.size op) fam lo len
      | (.inr g', ks') =>
        ∃ fW : ℕ → ℕ,
          dagBalGate n fam (K.size op) (K.outputCount op) (D.gateDesc K f op)
            (D.outDesc K f op) bf lo len g =
            (D.gateDesc K f op g').map (dagRelabel fW) ∧
          ∀ w, w < (D.code op).2.length + (D.code op).2.length + (D.code op).1.length →
            ∃ s ≤ (bf - 1) * (dagOutSteps D op + 3) + 1,
              (outRunStep ((D, K), wireCap))^[s] (.ret (some w) ks') = .ret (some (fW w)) ks ∧
              fW w < n + dagBalSize (K.size op) fam lo len := by
  have hInpN : D.inputs balNode = n := by rw [D.inputs_of_getElem? hbal]; rfl
  intro bf
  induction bf with
  | zero =>
    intro lo len hlen _ hpow _ _
    simp only [pow_zero] at hpow; omega
  | succ bf' ih =>
    intro lo len hlen hlo hpow g ks
    have hkNe : k ≠ 0 := by omega
    have hKbal : K.size balNode = memberSizeSum fam k + (k - 1) * K.size op := by
      rw [(hK balNode).1, hD.code_eq hbal]
      simp only [DagNode.eval, (hK op).1, DagCodeFamilySums.memberSizeSum_eq, dagPrefix]
      rw [length_balancedCode _ _ _ (by simp; omega)]
      simp [Function.comp_def]
    have hbalSizeLe : ∀ lo' len', 1 ≤ len' → lo' + len' ≤ k →
        dagBalSize (K.size op) fam lo' len' ≤ K.size balNode := fun lo' len' h1 h2 => by
      rw [hKbal]; exact dagBalSize_le_full (K.size op) fam h2 h1
    have hnAddSize : n + dagBalSize (K.size op) fam lo len ≤ wireCap := by
      have h1 := hbalSizeLe lo len hlen hlo
      have h2 := dagWireCap_inputs_add_size_lt (K := K) hbalLt
      omega
    unfold balGateRun
    rw [Function.iterate_succ_apply]
    by_cases h1 : len ≤ 1
    · have hlenEq : len = 1 := by omega
      have hStep : balGateStep ((n, K.size op, fam), (f, balNode))
          (.inl (bf' + 1, lo, len, g, ks)) = .inr (.inl (lo, g), ks) := by
        simp only [balGateStep, h1, ↓reduceIte]
      rw [hStep, balGateStep_inr]
      refine ⟨by omega, id, ?_, ?_⟩
      · rw [dagBalGate, ite_eq_left h1]
        cases (DagCodeFamily.member fam lo).1[g]? with
        | none => rfl
        | some gate => simp [dagRelabel_id]
      · intro w hw
        have hsz : (DagCodeFamily.member fam lo).1.length = dagBalSize (K.size op) fam lo len := by
          have hsz1 := dagBalSize_eq (lo := lo) n fam (D.code op) (D.code unit) hlen
          rw [← (hK op).1] at hsz1
          rw [hsz1, hlenEq, dagBalancedRange_one]
        exact ⟨0, by simp [h1], rfl, show w < n + dagBalSize (K.size op) fam lo len by omega⟩
    · have hlen2 : 2 ≤ len := by omega
      have hhalves := dag_halves_le hlen2 hpow
      have hloL : 1 ≤ len / 2 := by omega
      have hloR : 1 ≤ len - len / 2 := by omega
      set sop := K.size op
      set oop := K.outputCount op
      set h := len / 2
      set sL := dagBalSize sop fam lo h
      set sR := dagBalSize sop fam (lo + h) (len - h)
      have hsEq : sL + sR + sop = dagBalSize sop fam lo len :=
        dagBalSize_halves sop fam lo hlen2
      by_cases hgt : g < sL + sR
      · by_cases hgL : g < sL
        · have hStep : balGateStep ((n, sop, fam), (f, balNode))
              (.inl (bf' + 1, lo, len, g, ks)) = .inl (bf', lo, h, g, ks) := by
            dsimp only [balGateStep, Function.comp_apply]
            rw [ite_eq_right h1, ite_eq_left hgt, ite_eq_left hgL]
          rw [hStep]
          have hIH := ih lo h hloL (by omega) hhalves.1 g ks
          unfold balGateRun at hIH
          have hgateEq : dagBalGate n fam sop oop (D.gateDesc K f op) (D.outDesc K f op)
              (bf' + 1) lo len g =
              dagBalGate n fam sop oop (D.gateDesc K f op) (D.outDesc K f op) bf' lo h g := by
            rw [dagBalGate, ite_eq_right h1, dagCompGate, ite_eq_left hgt,
              dagAppendGate, ite_eq_left hgL]
          rw [hgateEq]
          generalize (balGateStep ((n, sop, fam), (f, balNode)))^[bf']
              (.inl (bf', lo, h, g, ks)) = result at hIH ⊢
          match result with
          | .inl _ | .inr (.inl _, _) =>
            obtain ⟨hlo', fW, hEq, hRun⟩ := hIH
            refine ⟨hlo', fW, hEq, fun w hw => ?_⟩
            obtain ⟨s, hs, hr, hlt⟩ := hRun w hw
            exact ⟨s, by split_ifs at hs ⊢ <;> omega, hr, by omega⟩
          | .inr (.inr _, _) =>
            obtain ⟨fW, hEq, hRun⟩ := hIH
            refine ⟨fW, hEq, fun w hw => ?_⟩
            obtain ⟨s, hs, hr, hlt⟩ := hRun w hw
            have hle : (bf' - 1) * (dagOutSteps D op + 3) ≤ bf' * (dagOutSteps D op + 3) :=
              Nat.mul_le_mul_right _ (Nat.sub_le bf' 1)
            exact ⟨s, by simp only [Nat.add_sub_cancel]; omega, hr, by omega⟩
        · have hStep : balGateStep ((n, sop, fam), (f, balNode))
              (.inl (bf' + 1, lo, len, g, ks)) =
              .inl (bf', lo + h, len - h, g - sL, .shift n sL :: ks) := by
            dsimp only [balGateStep, Function.comp_apply]
            rw [ite_eq_right h1, ite_eq_left hgt, ite_eq_right hgL]
          rw [hStep]
          have hIH := ih (lo + h) (len - h) hloR (by omega) hhalves.2 (g - sL) (.shift n sL :: ks)
          unfold balGateRun at hIH
          have hgateEq : dagBalGate n fam sop oop (D.gateDesc K f op) (D.outDesc K f op)
              (bf' + 1) lo len g =
              (dagBalGate n fam sop oop (D.gateDesc K f op) (D.outDesc K f op) bf'
                (lo + h) (len - h) (g - sL)).map (dagRelabel (Circuit.shiftCodeWire n sL)) := by
            rw [dagBalGate, ite_eq_right h1, dagCompGate, ite_eq_left hgt,
              dagAppendGate, ite_eq_right hgL]; rfl
          rw [hgateEq]
          have hShiftStep : ∀ v, v < n + sR →
              outRunStep ((D, K), wireCap) (.ret (some v) (.shift n sL :: ks)) =
                .ret (some (Circuit.shiftCodeWire n sL v)) ks ∧
              Circuit.shiftCodeWire n sL v < n + dagBalSize sop fam lo len := fun v hv => by
            have hvLt : Circuit.shiftCodeWire n sL v < n + dagBalSize sop fam lo len := by
              unfold Circuit.shiftCodeWire; split_ifs <;> omega
            refine ⟨?_, hvLt⟩
            simp only [outRunStep, outRetWire,
              show Circuit.shiftCodeWire n sL v ≤ wireCap by omega,
              ↓reduceIte]
          have hbfPos : 1 ≤ bf' := by
            cases bf' with
            | zero => have := hhalves.2; simp only [pow_zero] at this; omega
            | succ _ => omega
          generalize (balGateStep ((n, sop, fam), (f, balNode)))^[bf']
              (.inl (bf', lo + h, len - h, g - sL, .shift n sL :: ks)) = result at hIH ⊢
          match result with
          | .inl _ | .inr (.inl _, _) =>
            obtain ⟨hlo', fW, hEq, hRun⟩ := hIH
            refine ⟨hlo', fun w => Circuit.shiftCodeWire n sL (fW w), ?_, fun w hw => ?_⟩
            · rw [hEq, Option.map_map]; congr 1; funext gate; exact dagRelabel_comp _ _ gate
            · obtain ⟨s, hs, hr, hlt⟩ := hRun w hw
              obtain ⟨hSh, hShLt⟩ := hShiftStep (fW w) hlt
              refine ⟨s + 1, by split_ifs at hs ⊢ <;> omega, ?_, hShLt⟩
              rw [Function.iterate_succ_apply', hr, hSh]
          | .inr (.inr _, _) =>
            obtain ⟨fW, hEq, hRun⟩ := hIH
            refine ⟨fun w => Circuit.shiftCodeWire n sL (fW w), ?_, fun w hw => ?_⟩
            · rw [hEq, Option.map_map]; congr 1; funext gate; exact dagRelabel_comp _ _ gate
            · obtain ⟨s, hs, hr, hlt⟩ := hRun w hw
              obtain ⟨hSh, hShLt⟩ := hShiftStep (fW w) hlt
              have hmul : bf' * (dagOutSteps D op + 3) =
                  (bf' - 1) * (dagOutSteps D op + 3) + (dagOutSteps D op + 3) := by
                have : bf' = (bf' - 1) + 1 := by omega
                conv_lhs => rw [this]
                ring
              refine ⟨s + 1, by simp only [Nat.add_sub_cancel]; omega, ?_, hShLt⟩
              rw [Function.iterate_succ_apply', hr, hSh]
      · have hStep : balGateStep ((n, sop, fam), (f, balNode))
            (.inl (bf' + 1, lo, len, g, ks)) =
            .inr (.inr (g - (sL + sR)), .bal f balNode bf' lo len :: ks) := by
          dsimp only [balGateStep, Function.comp_apply]
          rw [ite_eq_right h1, ite_eq_right hgt]
        rw [hStep, balGateStep_inr]
        refine ⟨dagBalWire n fam sop oop (D.outDesc K f op) bf' lo len, ?_, fun w hw => ?_⟩
        · rw [dagBalGate, ite_eq_right h1, dagCompGate, ite_eq_right hgt]; rfl
        · exact outRun_bal_eval hD hB hK hcap hbal hbalLt hopLt hOpEval bf' lo len hlen2 hlo
            hpow w ks hw

/-- At a returned gate the relabeling of each argument runs within the node's budget. -/
private abbrev GateDescResult (D : AugDag) (K : DagCache) (wireCap fuel i g : ℕ)
    (ks : List OutCont) (result : GateDescState) : Prop :=
  match result with
  | .inr (none, _) => D.gateDesc K fuel i g = none
  | .inr (some (il, sub, gl), ks') =>
    ∃ fW : ℕ → ℕ,
      D.gateDesc K fuel i g = (gateLeafLookup D il sub gl).map (dagRelabel fW) ∧
      ∀ gate, gateLeafLookup D il sub gl = some gate → ∀ w ∈ gate.2,
        ∃ s ≤ dagOutSteps D i,
          (outRunStep ((D, K), wireCap))^[s] (.ret (some w) ks') = .ret (some (fW w)) ks ∧
          fW w < D.inputs i + (D.code i).1.length
  | .inl _ => False

/-- Compose a child lookup with its wire continuation. The parent code bounds the relabeled
arguments directly, independently of how the continuation computes them. -/
private theorem GateDescResult.relabel {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D)
    {wireCap fuel i g j g' cost : ℕ} {ks stk : List OutCont} {result : GateDescState}
    (hi : i < fuel + 1) (cap : D.inputs i + (D.code i).1.length ≤ wireCap)
    (child : GateDescResult D K wireCap fuel j g' stk result) (f : ℕ → ℕ)
    (eq : D.gateDesc K (fuel + 1) i g = (D.gateDesc K fuel j g').map (dagRelabel f))
    (room : dagOutSteps D j + cost ≤ dagOutSteps D i)
    (resume : ∀ w, w < D.inputs j + (D.code j).1.length → f w ≤ wireCap → ∃ t ≤ cost,
      (outRunStep ((D, K), wireCap))^[t] (.ret (some w) stk) = .ret (some (f w)) ks) :
    GateDescResult D K wireCap (fuel + 1) i g ks result := by
  rcases result with _ | ⟨_ | ⟨il, sub, gl⟩, tail⟩
  · exact child
  · exact eq.trans (by rw [show D.gateDesc K fuel j g' = none from child]; rfl)
  obtain ⟨label, heq, run⟩ := child
  have mapped : D.gateDesc K (fuel + 1) i g =
      (gateLeafLookup D il sub gl).map (dagRelabel (fun w => f (label w))) := by
    rw [eq, heq, Option.map_map]
    congr 1
    funext gate
    exact dagRelabel_comp _ _ gate
  refine ⟨_, mapped, fun gate hg w hw => ?_⟩
  have bound : f (label w) < D.inputs i + (D.code i).1.length := by
    rw [D.gateDesc_eq hD hK (fuel + 1) i hi g, hg, Option.map_some] at mapped
    exact codeBounded_gate_arg (hB.1 i) (List.mem_of_getElem? mapped)
      (List.mem_map.2 ⟨w, hw, rfl⟩)
  obtain ⟨s, hs, childRun, hwChild⟩ := run gate hg w hw
  obtain ⟨t, ht, finish⟩ := resume (label w) hwChild (bound.le.trans cap)
  refine ⟨t + s, by omega, ?_, bound⟩
  rw [Function.iterate_add_apply, childRun, finish]

private theorem gateDescRun_eval {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {wireCap : ℕ} (hcap : dagWireCap D K ≤ wireCap) :
    ∀ fuel i, i < fuel → i < D.nodes.length → ∀ g ks,
      match (gateDescStep (D, K))^[fuel] (.inl (fuel, i, g, ks)) with
      | .inr (none, _) => D.gateDesc K fuel i g = none
      | .inr (some (il, sub, gl), ks') =>
        ∃ fW : ℕ → ℕ,
          D.gateDesc K fuel i g = (gateLeafLookup D il sub gl).map (dagRelabel fW) ∧
          ∀ gate, gateLeafLookup D il sub gl = some gate → ∀ w ∈ gate.2,
            ∃ s ≤ dagOutSteps D i,
              (outRunStep ((D, K), wireCap))^[s] (.ret (some w) ks') = .ret (some (fW w)) ks ∧
              fW w < D.inputs i + (D.code i).1.length
      | .inl _ => False
  | 0, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero i)
  | fuel + 1, i, hi, hiN, g, ks => by
    have hx : D.nodes[i]? = some D.nodes[i] := List.getElem?_eq_getElem hiN
    have hch : ∀ j ∈ D.nodes[i].children, j < i := fun j hj => hD.lt hx hj
    have ih : ∀ j ∈ D.nodes[i].children, ∀ g' ks',
        GateDescResult D K wireCap fuel j g' ks'
          ((gateDescStep (D, K))^[fuel] (.inl (fuel, j, g', ks'))) :=
      fun j hj => gateDescRun_eval hD hB hK hcap fuel j (by have := hch j hj; omega)
        (by have := hch j hj; omega)
    have hSteps := dagOutSteps_of_getElem? hD hx
    have hInpSizeCap : D.inputs i + (D.code i).1.length ≤ wireCap := by
      have h1 := dagWireCap_inputs_add_size_lt (K := K) hiN
      rw [(hK i).1] at h1; omega
    rw [Function.iterate_succ_apply]
    cases hnd : D.nodes[i] with
    | leaf | gen | subst | propagate =>
      rw [hnd] at hx
      simp only [gateDescStep, hx, gateDescStep_inr]
      have lookup : D.gateDesc K (fuel + 1) i g = gateLeafLookup D i 0 g := by
        simp only [Dag.gateDesc, gateLeafLookup, hx]
      refine ⟨id, ?_, fun gate hg w hw => ?_⟩
      · simp [lookup, show dagRelabel id = id from funext dagRelabel_id]
      · rw [← lookup, D.gateDesc_eq hD hK (fuel + 1) i hi g] at hg
        exact ⟨0, Nat.zero_le _, rfl, codeBounded_gate_arg (hB.1 i) (List.mem_of_getElem? hg) hw⟩
    | wire =>
      rw [hnd] at hx
      simp only [gateDescStep, hx, gateDescStep_inr, Dag.gateDesc]
    | pi n k fam =>
      rw [hnd] at hx hSteps
      rw [hSteps]; simp only [dagOutStepsStep]
      by_cases hpi : g < memberSizeSum fam k
      · set t := dagLocate (memberSizeSum fam) k g
        have hStep : gateDescStep (D, K) (.inl (fuel + 1, i, g, ks)) =
            .inr (some (i, t, g - memberSizeSum fam t), .shift n (memberSizeSum fam t) :: ks) := by
          simp only [gateDescStep, hx, hpi, ↓reduceIte, t]
        rw [hStep, gateDescStep_inr]
        refine ⟨Circuit.shiftCodeWire n (memberSizeSum fam t), ?_, fun gate hg w hw => ?_⟩
        · simp only [Dag.gateDesc, gateLeafLookup, hx, gateAt_eq_locate, hpi, ↓reduceIte, t]
        · have hgt : D.gateDesc K (fuel + 1) i g =
              some (dagRelabel (Circuit.shiftCodeWire n (memberSizeSum fam t)) gate) := by
            simp only [Dag.gateDesc, hx, gateAt_eq_locate, hpi, ↓reduceIte]
            simp only [gateLeafLookup, hx] at hg
            rw [hg]; rfl
          rw [D.gateDesc_eq hD hK (fuel + 1) i hi g] at hgt
          have hwMem : Circuit.shiftCodeWire n (memberSizeSum fam t) w ∈
              (dagRelabel (Circuit.shiftCodeWire n (memberSizeSum fam t)) gate).2 :=
            List.mem_map.2 ⟨w, hw, rfl⟩
          have hcb := codeBounded_gate_arg (hB.1 i) (List.mem_of_getElem? hgt) hwMem
          refine ⟨1, le_rfl, ?_, hcb⟩
          simp only [Function.iterate_one, outRunStep, outRetWire,
            show Circuit.shiftCodeWire n (memberSizeSum fam t) w ≤ wireCap by omega, ↓reduceIte]
      · have hStep : gateDescStep (D, K) (.inl (fuel + 1, i, g, ks)) = .inr (none, []) := by
          simp only [gateDescStep, hx, hpi, ↓reduceIte]
        rw [hStep, gateDescStep_inr]
        simp only [Dag.gateDesc, hx, gateAt_eq_locate, hpi, ↓reduceIte]
    | append n c d =>
      rw [hnd] at hx hSteps ih
      by_cases hgc : g < K.size c
      · simp only [gateDescStep, hx, hgc, ↓reduceIte]
        refine GateDescResult.relabel hD hB hK hi hInpSizeCap
          (ih c (by simp [DagNode.children]) g ks) id ?_ (cost := 0) ?_ ?_
        · simp only [Dag.gateDesc, hx, dagAppendGate, hgc, ↓reduceIte, Option.map_id, id_eq,
            show dagRelabel id = id from funext dagRelabel_id]
        · rw [hSteps, dagOutStepsStep]; omega
        · exact fun _ _ _ => ⟨0, le_rfl, rfl⟩
      · simp only [gateDescStep, hx, hgc, ↓reduceIte]
        refine GateDescResult.relabel hD hB hK hi hInpSizeCap
          (ih d (by simp [DagNode.children]) (g - K.size c) (.shift n (K.size c) :: ks))
          (Circuit.shiftCodeWire n (K.size c)) ?_ (cost := 1) ?_ ?_
        · simp only [Dag.gateDesc, hx, dagAppendGate, hgc, ↓reduceIte]; rfl
        · rw [hSteps, dagOutStepsStep]; omega
        · exact fun w _ hw => ⟨1, le_rfl, by simp [outRunStep, outRetWire, hw]⟩
    | parallel n p a b =>
      rw [hnd] at hx hSteps ih
      by_cases hga : g < K.size a
      · simp only [gateDescStep, hx, hga, ↓reduceIte]
        refine GateDescResult.relabel hD hB hK hi hInpSizeCap
          (ih a (by simp [DagNode.children]) g (.parL n p :: ks)) (dagParLeft n p)
          ?_ (cost := 1) ?_ ?_
        · simp only [Dag.gateDesc, hx, dagAppendGate, hga, ↓reduceIte]
        · rw [hSteps, dagOutStepsStep]; omega
        · exact fun w _ hw => ⟨1, le_rfl, by simp [outRunStep, outRetWire, hw]⟩
      · simp only [gateDescStep, hx, hga, ↓reduceIte]
        refine GateDescResult.relabel hD hB hK hi hInpSizeCap
          (ih b (by simp [DagNode.children]) (g - K.size a) (.parR n p (K.size a) :: ks))
          (fun w => Circuit.shiftCodeWire (n + p) (K.size a) (dagParRight n p w))
          ?_ (cost := 1) ?_ ?_
        · simp only [Dag.gateDesc, hx, dagAppendGate, hga, ↓reduceIte, Option.map_map]
          congr 1; funext gt; exact dagRelabel_comp _ _ gt
        · rw [hSteps, dagOutStepsStep]; omega
        · exact fun w _ hw => ⟨1, le_rfl, by simp [outRunStep, outRetWire, hw]⟩
    | replicate n k c =>
      rw [hnd] at hx hSteps ih
      by_cases hrep : 0 < K.size c ∧ g / K.size c < k
      · simp only [gateDescStep, hx, ite_eq_left hrep]
        refine GateDescResult.relabel hD hB hK hi hInpSizeCap
          (ih c (by simp [DagNode.children]) (g % K.size c)
            (.rep n (K.size c) k (g / K.size c) :: ks))
          (Circuit.replicateWire n (K.size c) k (g / K.size c)) ?_ (cost := 1) ?_ ?_
        · simp only [Dag.gateDesc, hx, ite_eq_left hrep]
        · rw [hSteps, dagOutStepsStep]; omega
        · exact fun w _ hw => ⟨1, le_rfl, by simp [outRunStep, outRetWire, hw]⟩
      · simp only [gateDescStep, hx, hrep, ↓reduceIte, gateDescStep_inr, Dag.gateDesc]
    | comp n d c =>
      rw [hnd] at hx hSteps hch ih
      by_cases hgc : g < K.size c
      · simp only [gateDescStep, hx, hgc, ↓reduceIte]
        refine GateDescResult.relabel hD hB hK hi hInpSizeCap
          (ih c (by simp [DagNode.children]) g ks) id ?_ (cost := 0) ?_ ?_
        · simp only [Dag.gateDesc, hx, dagCompGate, hgc, ↓reduceIte, Option.map_id, id_eq,
            show dagRelabel id = id from funext dagRelabel_id]
        · rw [hSteps, dagOutStepsStep]; omega
        · exact fun _ _ _ => ⟨0, le_rfl, rfl⟩
      · simp only [gateDescStep, hx, hgc, ↓reduceIte]
        refine GateDescResult.relabel hD hB hK hi hInpSizeCap
          (ih d (by simp [DagNode.children]) (g - K.size c)
            (.compC fuel c n (K.size c) (K.outputCount c) :: ks))
          (dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c))
          ?_ (cost := dagOutSteps D c + 1) ?_ ?_
        · simp only [Dag.gateDesc, hx, dagCompGate, hgc, ↓reduceIte]; rfl
        · rw [hSteps, dagOutStepsStep]; omega
        · have hc := hch c (by simp [DagNode.children])
          exact fun w _ hw => run_comp_frame hD hK hcap (by omega)
            (fun v => outRun_eval hD hB hK hcap fuel c (by omega) (by omega) v ks) hw
    | balanced n op unit k fam =>
      rw [hnd] at hx hSteps hch ih
      have hopMem : op ∈ (DagNode.balanced n op unit k fam : AugNode).children := by
        simp [DagNode.children]
      have hunitMem : unit ∈ (DagNode.balanced n op unit k fam : AugNode).children := by
        simp [DagNode.children]
      have hInpI : D.inputs i = n := by rw [D.inputs_of_getElem? hx]; rfl
      by_cases hk0 : k = 0
      · simp only [gateDescStep, hx, hk0, ↓reduceIte]
        refine GateDescResult.relabel hD hB hK hi hInpSizeCap
          (ih unit hunitMem g ks) id ?_ (cost := 0) ?_ ?_
        · simp only [Dag.gateDesc, hx, hk0, ↓reduceIte, Option.map_id, id_eq,
            show dagRelabel id = id from funext dagRelabel_id]
        · rw [hSteps, dagOutStepsStep, ite_eq_left hk0]; omega
        · exact fun _ _ _ => ⟨0, le_rfl, rfl⟩
      · have hopLt : op < fuel := by have := hch op hopMem; omega
        have hopLtN : op < D.nodes.length := by have := hch op hopMem; omega
        have hWB := hB.2.2.2.2.2.1 i n op unit k fam hx
        have hSzBal : dagBalSize (K.size op) fam 0 k = (D.code i).1.length := by
          rw [hD.code_eq hx]
          simp only [DagNode.eval, (hK op).1, dagBalSize, Nat.zero_add,
            DagCodeFamilySums.memberSizeSum_eq, dagPrefix, List.range_zero, List.map_nil,
            List.sum_nil, Nat.sub_zero]
          rw [length_balancedCode _ _ _ (by simp; omega)]
          simp [Function.comp_def]
        have hBalSpec := balGateRun_spec hD hB hK hcap hx hiN hopLt
          (outRun_eval hD hB hK hcap fuel op hopLt hopLtN)
          (dagBalFuel k) 0 k (by omega) (by omega) (two_mul_le_two_pow_dagBalFuel k) g ks
        have hEqBal : D.gateDesc K (fuel + 1) i g =
            dagBalGate n fam (K.size op) (K.outputCount op) (D.gateDesc K fuel op)
              (D.outDesc K fuel op) (dagBalFuel k) 0 k g := by
          simp only [Dag.gateDesc, hx, hk0, ↓reduceIte]
        cases hbr : balGateRun n (K.size op) fam fuel i (dagBalFuel k) 0 k g ks with
        | mk res ks' =>
          rw [hbr] at hBalSpec
          cases res with
          | inl p =>
            rcases p with ⟨lo', g'⟩
            obtain ⟨_, fW, hfEq, hRun⟩ := hBalSpec
            have hStep : gateDescStep (D, K) (.inl (fuel + 1, i, g, ks)) =
                .inr (some (i, lo', g'), ks') := by
              simp only [gateDescStep, hx, hk0, ↓reduceIte, hbr]
            rw [hStep, gateDescStep_inr]
            refine ⟨fW, ?_, fun gate hg w hw => ?_⟩
            · simp only [gateLeafLookup, hx]; rw [hEqBal, hfEq]
            · simp only [gateLeafLookup, hx] at hg
              have hwLt : w < n + (DagCodeFamily.member fam lo').1.length :=
                codeBounded_gate_arg (hWB.2.2 lo' (by omega)).1 (List.mem_of_getElem? hg) hw
              obtain ⟨s, hs, hrun, hlt⟩ := hRun w hwLt
              refine ⟨s, ?_, hrun, by omega⟩
              rw [hSteps, dagOutStepsStep]
              by_cases hk1 : k ≤ 1
              · simp only [hk0, hk1, ↓reduceIte] at hs ⊢; omega
              · simp only [hk0, hk1, ↓reduceIte] at hs ⊢
                have hpos : 1 ≤ dagOutSteps D op + 3 := by omega
                have hmul : dagBalFuel k ≤ dagBalFuel k * (dagOutSteps D op + 3) :=
                  Nat.le_mul_of_pos_right _ hpos
                omega
          | inr g' =>
            obtain ⟨fW, hfEq, hRun⟩ := hBalSpec
            have hStep : gateDescStep (D, K) (.inl (fuel + 1, i, g, ks)) =
                .inl (fuel, op, g', ks') := by
              simp only [gateDescStep, hx, hk0, ↓reduceIte, hbr]
            rw [hStep]
            have hkGt1 : ¬ k ≤ 1 := by
              intro hk1
              have hbfPos : dagBalFuel k = (dagBalFuel k - 1) + 1 := by unfold dagBalFuel; omega
              unfold balGateRun at hbr
              rw [hbfPos, Function.iterate_succ_apply] at hbr
              simp only [balGateStep, hk1, ↓reduceIte, balGateStep_inr] at hbr
              exact absurd (congrArg Prod.fst hbr) (by simp)
            refine GateDescResult.relabel hD hB hK hi hInpSizeCap (ih op hopMem g' ks')
              fW (hEqBal.trans hfEq) (cost := (dagBalFuel k - 1) * (dagOutSteps D op + 3) + 1)
              ?_ ?_
            · rw [hSteps, dagOutStepsStep, ite_eq_right hk0, ite_eq_right hkGt1]
              have hbfPos : dagBalFuel k = (dagBalFuel k - 1) + 1 := by
                unfold dagBalFuel; omega
              conv_rhs => rw [hbfPos, Nat.add_mul, Nat.one_mul]
              omega
            · intro w hw _
              rw [hWB.2.1] at hw
              obtain ⟨steps, time, result, _⟩ := hRun w hw
              exact ⟨steps, time, result⟩

/-- Exact agreement of `gateDescBounded` with `Dag.gateDesc` under `dagOutSteps D i ≤ steps`. -/
theorem gateDescBounded_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {steps fuel i g : ℕ}
    (hi : i < fuel) (hiN : i < D.nodes.length) (hsteps : dagOutSteps D i ≤ steps) :
    gateDescBounded D K steps fuel i g = D.gateDesc K fuel i g := by
  unfold gateDescBounded
  have h := gateDescRun_eval hD hB hK (le_refl (dagWireCap D K)) fuel i hi hiN g []
  cases hr : (gateDescStep (D, K))^[fuel] (.inl (fuel, i, g, [])) with
  | inl _ => rw [hr] at h; exact False.elim h
  | inr r =>
    rw [hr] at h
    rcases r with ⟨opt, ks'⟩
    cases opt with
    | none => exact h.symm
    | some p =>
      rcases p with ⟨il, sub, gl⟩
      obtain ⟨fW, hfEq, hRun⟩ := h
      rw [hfEq]
      cases hg : gateLeafLookup D il sub gl with
      | none => simp [hg]
      | some gate =>
        simp only [hg, Option.map_some, dagRelabel, Option.some.injEq, Prod.map, id_eq,
          Prod.mk.injEq, true_and]
        apply List.map_congr_left
        intro w hw
        obtain ⟨s, hs, hrun, _⟩ := hRun gate hg w hw
        unfold outRun
        rw [iterate_add_of_fixed _ hrun rfl (show s ≤ steps by omega)]
        rfl

private theorem balGateStep_polyTime :
    ComputableInPolyTime (fun q : BalGatePar × BalGateState => balGateStep q.1 q.2)
      (encProd eBalGatePar eBalGateState) eBalGateState := by
  let encL := encProd encUnary (encProd encNat (encProd encNat (encProd encNat (encList eOutCont))))
  let encR := encProd (encSum (encProd encNat encNat) encNat) (encList eOutCont)
  let encQ := encProd eBalGatePar eBalGateState
  poly_fields ⟨⟨⟨hn, hsop, hfam⟩, hf, hbn⟩, _⟩ from encQ
  have hres := sumElimPair (snd eBalGatePar eBalGateState)
    -- inl (bf, lo, len, g, ks)
    (by
      poly_fields ⟨hp, hbf, hlo, hlen, hg, hks⟩ from encProd encQ encL
      have hn' := hn.comp hp; have hsop' := hsop.comp hp; have hfam' := hfam.comp hp
      have hf' := hf.comp hp; have hbn' := hbn.comp hp
      have hbf' := unary_sub' hbf (const 1)
      have hh := binary_div' hlen (const 2)
      have hloR := binary_add' hlo hh
      have hlenR := binary_sub' hlen hh
      have hsL := dagBalSize_polyTime hsop' hfam' hlo hh
      have hsR := dagBalSize_polyTime hsop' hfam' hloR hlenR
      have hsTot := binary_add' hsL hsR
      have hzero : ComputableInPolyTime (fun _ : (BalGatePar × BalGateState) × _ =>
          (Sum.inr (.inl (0, 0), []) : BalGateState)) (encProd encQ encL) eBalGateState :=
        const _
      have hleaf := (sumInr encL encR).comp
        (((sumInl (encProd encNat encNat) encNat).comp (hlo.prod hg)).prod hks)
      have hgoL := (sumInl encL encR).comp (hbf'.prod (hlo.prod (hh.prod (hg.prod hks))))
      have hgoR := (sumInl encL encR).comp
        (hbf'.prod (hloR.prod (hlenR.prod ((binary_sub' hg hsL).prod
          (cons' (eOutCont_shift_polyTime hn' hsL) hks)))))
      have hgoOp := (sumInr encL encR).comp
        (((sumInr (encProd encNat encNat) encNat).comp (binary_sub' hg hsTot)).prod
          (cons' (eOutCont_bal_polyTime hf' hbn' hbf' hlo hlen) hks))
      exact ite_decide (binary_eq' (unary_to_binary.comp hbf) (const 0)) hzero
        (ite_decide (binary_le' hlen (const 1)) hleaf
          (ite_decide (binary_lt' hg hsTot)
            (ite_decide (binary_lt' hg hsL) hgoL hgoR) hgoOp)))
    -- inr done
    ((sumInr encL encR).comp (snd encQ encR))
  refine hres.of_enc_eq fun q => ?_
  apply congrArg eBalGateState
  rcases q with ⟨⟨⟨n, sop, fam⟩, ⟨f, bn⟩⟩, st⟩
  cases st with
  | inr done => rfl
  | inl x =>
    rcases x with ⟨bf, lo, len, g, ks⟩
    cases bf with
    | zero => simp [balGateStep]
    | succ bf' =>
      simp only [Function.comp_apply, balGateStep, Sum.elim_inl, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel]

-- The interval endpoints shrink during descent. Their size bound R can
-- therefore be tighter than the bound B for the gate index and stack.
private def balGateBound (L U B R : ℕ) : BalGateState → Prop
  | .inl (bf, lo, len, g, ks) =>
    bf ≤ U ∧ (lo + len).size ≤ R ∧ g.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .inr (.inl (lo, g), ks) =>
    lo.size ≤ B ∧ g.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .inr (.inr g, ks) =>
    g.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k

private def balGateStateOk (L U B : ℕ) : BalGateState → Prop :=
  balGateBound L U B B

private theorem balGateBound.step (par : BalGatePar) {L U B R : ℕ}
    (hU : par.2.1 ≤ U ∧ par.2.2 ≤ U) (hn : par.1.1.size ≤ B) (hR : R ≤ B)
    {st : BalGateState} (hok : balGateBound L U B R st)
    (hB2 : ∀ lo len, (lo + len).size ≤ R →
      (dagBalSize par.1.2.1 par.1.2.2 lo (len / 2)).size ≤ B) :
    balGateBound (L + 1) U B R (balGateStep par st) := by
  rcases par with ⟨⟨n, sop, fam⟩, ⟨f, bn⟩⟩
  cases st with
  | inr r =>
    rcases r with ⟨res, ks⟩
    cases res with
    | inl p =>
      obtain ⟨hlo, hg, hlen, hks⟩ := hok
      exact ⟨hlo, hg, by omega, hks⟩
    | inr g =>
      obtain ⟨hg, hlen, hks⟩ := hok
      exact ⟨hg, by omega, hks⟩
  | inl x =>
    rcases x with ⟨bf, lo, len, g, ks⟩
    obtain ⟨hbf, hll, hg, hlen, hks⟩ := hok
    cases bf with
    | zero => exact ⟨by simp, by simp, by simp, by simp⟩
    | succ bf' =>
      dsimp only [balGateStep, Function.comp_apply]
      split_ifs with h1 h2 h3
      · exact ⟨(Nat.size_le_size (Nat.le_add_right lo len)).trans (hll.trans hR), hg, by omega, hks⟩
      · exact ⟨by omega,
          (Nat.size_le_size (Nat.add_le_add_left (Nat.div_le_self len 2) lo)).trans hll,
          hg, by omega, hks⟩
      · have hsum : lo + len / 2 + (len - len / 2) = lo + len := by omega
        refine ⟨by omega, by rw [hsum]; exact hll,
          (Nat.size_le_size (Nat.sub_le _ _)).trans hg, outContOk.cons (by omega) hks ?_⟩
        exact ⟨hn, hB2 lo len hll⟩
      · refine ⟨(Nat.size_le_size (Nat.sub_le _ _)).trans hg, outContOk.cons (by omega) hks ?_⟩
        exact ⟨hU.1, hU.2, by omega, hll.trans hR⟩

private theorem balGateStep_ok (par : BalGatePar) {L U B : ℕ}
    (hU : par.2.1 ≤ U ∧ par.2.2 ≤ U)
    (hB : par.1.1.size ≤ B ∧ (eAugFamily par.1.2.2).length + par.1.2.1.size + 21 ≤ B)
    {st : BalGateState} (hok : balGateStateOk L U B st)
    (hB2 : ∀ lo len, (lo + len).size ≤ B →
      (dagBalSize par.1.2.1 par.1.2.2 lo (len / 2)).size ≤ B) :
    balGateStateOk (L + 1) U B (balGateStep par st) :=
  balGateBound.step par hU hB.1 le_rfl hok hB2

private theorem balGateBound.descend {n sop f bn L U B R : ℕ} {fam : AugFamily}
    (hf : f ≤ U) (hbn : bn ≤ U) (hn : n.size ≤ B)
    (hB : 2 * R + (eAugFamily fam).length + sop.size + 30 ≤ B)
    {st : BalGateState} (hok : balGateBound L U B R st) :
    balGateBound (L + 1) U B R (balGateStep ((n, sop, fam), (f, bn)) st) := by
  refine balGateBound.step _ ⟨hf, hbn⟩ hn (by omega) hok ?_
  intro lo len hll
  have hleft := Nat.size_le_size (Nat.add_le_add_left (Nat.div_le_self len 2) lo)
  have hlen := Nat.size_le_size ((Nat.div_le_self len 2).trans (Nat.le_add_left len lo))
  have := size_dagBalSize_le sop fam lo (len / 2)
  exact this.trans (by omega)

private theorem length_eBalGateState_le {L U B : ℕ} {st : BalGateState}
    (hok : balGateStateOk L U B st) :
    (eBalGateState st).length ≤ 6 * U + 10 * B + L * (20 * U + 40 * B + 41) + 16 := by
  cases st with
  | inl x =>
    rcases x with ⟨bf, lo, len, g, ks⟩
    obtain ⟨hbf, hll, hg, hlen, hmem⟩ := hok
    have hlo : lo.size ≤ B := (Nat.size_le_size (Nat.le_add_right lo len)).trans hll
    have hln : len.size ≤ B := (Nat.size_le_size (Nat.le_add_left len lo)).trans hll
    have hks := length_outConts_le hlen hmem
    enc_len [eBalGateState, length_encNat_eq_size]
  | inr r =>
    rcases r with ⟨res, ks⟩
    cases res with
    | inl p =>
      rcases p with ⟨lo, g⟩
      obtain ⟨hlo, hg, hlen, hmem⟩ := hok
      have hks := length_outConts_le hlen hmem
      enc_len [eBalGateState, length_encNat_eq_size]
    | inr g =>
      obtain ⟨hg, hlen, hmem⟩ := hok
      have hks := length_outConts_le hlen hmem
      enc_len [eBalGateState, length_encNat_eq_size]

private theorem balGateRun_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {n sop : γ → ℕ} {fam : γ → AugFamily} {f bn bf lo len g : γ → ℕ} {ks : γ → List OutCont}
    (hn : ComputableInPolyTime n encIn encNat)
    (hsop : ComputableInPolyTime sop encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hf : ComputableInPolyTime f encIn encUnary)
    (hbn : ComputableInPolyTime bn encIn encUnary)
    (hbf : ComputableInPolyTime bf encIn encUnary)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hlen : ComputableInPolyTime len encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat)
    (hks : ComputableInPolyTime ks encIn (encList eOutCont)) :
    ComputableInPolyTime
      (fun x => balGateRun (n x) (sop x) (fam x) (f x) (bn x) (bf x) (lo x) (len x) (g x) (ks x))
      encIn (encProd (encSum (encProd encNat encNat) encNat) (encList eOutCont)) := by
  let encL := encProd encUnary (encProd encNat (encProd encNat (encProd encNat (encList eOutCont))))
  let encR := encProd (encSum (encProd encNat encNat) encNat) (encList eOutCont)
  let U : γ → ℕ := fun x => f x + bn x + bf x + (encList eOutCont (ks x)).length + 4
  let B0 : γ → ℕ := fun x =>
    (n x).size + (lo x).size + (len x).size + (g x).size + (encList eOutCont (ks x)).length + 4
  let B : γ → ℕ := fun x =>
    2 * B0 x + (eAugFamily (fam x)).length + (sop x).size + 30
  let L0 : γ → ℕ := fun x => (encList eOutCont (ks x)).length
  have hpar : ComputableInPolyTime
      (fun x => ((n x, sop x, fam x), (f x, bn x))) encIn eBalGatePar :=
    (hn.prod (hsop.prod hfam)).prod (hf.prod hbn)
  have hst0 : ComputableInPolyTime
      (fun x => (Sum.inl (bf x, lo x, len x, g x, ks x) : BalGateState)) encIn eBalGateState :=
    (sumInl encL encR).comp (hbf.prod (hlo.prod (hlen.prod (hg.prod hks))))
  have hiter := (iterateWith_spec
    (step := fun p st => balGateStep p st) hpar hbf hst0 balGateStep_polyTime
    (fun x s => balGateBound (L0 x + s) (U x) (B x) (B0 x))
    (fun x => by
      have hadd := size_add_le_max (lo x) (len x)
      have hksl := list_length_le_encList eOutCont (ks x)
      refine ⟨by dsimp only [U]; omega, by dsimp only [B0]; omega, by dsimp only [B, B0]; omega,
        by dsimp only [L0]; omega, fun k hk => ?_⟩
      have hkl := mem_eOutCont_le_encList hk
      exact outContOk_mono (by dsimp only [U]; omega) (by dsimp only [B, B0]; omega)
        (outContOk_of_enc k))
    (fun x _ _ _ hok =>
      balGateBound.descend (by dsimp only [U]; omega) (by dsimp only [U]; omega)
        (by dsimp only [B, B0]; omega) le_rfl hok)
    (size := fun x =>
      6 * U x + 10 * B x + (L0 x + bf x) * (20 * U x + 40 * B x + 41) + 16)
    (by
      have hksPB : PolyBounded (fun x => (encIn x).length) L0 := hks.polyBounded_length
      have hfPB := hf.polyBounded
      have hbnPB := hbn.polyBounded
      have hbfPB := hbf.polyBounded
      have hnPB := (binary_size.comp hn).polyBounded
      have hsopPB := (binary_size.comp hsop).polyBounded
      have hloPB := (binary_size.comp hlo).polyBounded
      have hlenPB := (binary_size.comp hlen).polyBounded
      have hgPB := (binary_size.comp hg).polyBounded
      have hUPB : PolyBounded (fun x => (encIn x).length) U :=
        (((hfPB.add hbnPB).add hbfPB).add hksPB).add (PolyBounded.const 4)
      have hB0PB : PolyBounded (fun x => (encIn x).length) B0 :=
        ((((hnPB.add hloPB).add hlenPB).add hgPB).add hksPB).add (PolyBounded.const 4)
      have hBPB : PolyBounded (fun x => (encIn x).length) B :=
        ((((PolyBounded.const 2).mul hB0PB).add hfam.polyBounded_length).add hsopPB).add
          (PolyBounded.const 30)
      exact ((((PolyBounded.const 6).mul hUPB).add ((PolyBounded.const 10).mul hBPB)).add
        ((hksPB.add hbfPB).mul
          ((((PolyBounded.const 20).mul hUPB).add ((PolyBounded.const 40).mul hBPB)).add
            (PolyBounded.const 41)))).add (PolyBounded.const 16))
    (fun x s st hs hok => by
      have hok' : balGateStateOk (L0 x + s) (U x) (B x) st := by
        cases st with
        | inl y =>
          rcases y with ⟨bf', lo', len', g', ks'⟩
          obtain ⟨h1, h2, h3, h4, h5⟩ := hok
          exact ⟨h1, by dsimp only [B]; omega, h3, h4, h5⟩
        | inr r =>
          rcases r with ⟨res, ks'⟩
          cases res with
          | inl p => exact hok
          | inr g' => exact hok
      have hle := length_eBalGateState_le hok'
      have hmul : (L0 x + s) * (20 * U x + 40 * B x + 41) ≤
          (L0 x + bf x) * (20 * U x + 40 * B x + 41) :=
        Nat.mul_le_mul_right _ (by omega)
      exact hle.trans (Nat.add_le_add_right (Nat.add_le_add_left hmul _) _))).1
  have hres := sumElimPair hiter (const (encOut := encR) (.inl (0, 0), [])) (snd encIn encR)
  refine hres.of_enc_eq fun x => ?_
  apply congrArg encR
  dsimp only [Function.comp_apply, balGateRun]
  cases (balGateStep ((n x, sop x, fam x), (f x, bn x)))^[bf x]
      (.inl (bf x, lo x, len x, g x, ks x)) <;> rfl

private theorem gateDescStep_polyTime :
    ComputableInPolyTime (fun q : (AugDag × DagCache) × GateDescState => gateDescStep q.1 q.2)
      (encProd (encProd eAugDag eDagCache) eGateDescState) eGateDescState := by
  let encPar := encProd eAugDag eDagCache
  let encL := encProd encUnary (encProd encUnary (encProd encNat (encList eOutCont)))
  let encR := encProd (encOption (encProd encUnary (encProd encNat encNat))) (encList eOutCont)
  let encQ := encProd encPar eGateDescState
  poly_fields ⟨⟨hD, hK⟩, hstate⟩ from encQ
  have hres := sumElimPair hstate
    -- inl (fuel, i, g, ks)
    (by
      let encC := encProd encQ encL
      poly_fields ⟨hq, hfuel, hi, hg, hks⟩ from encC
      have hD' := hD.comp hq; have hK' := hK.comp hq
      have hf := unary_sub' hfuel (const 1)
      have hns := augDag_nodes_polyTime hD'
      have hget := ComputableInPolyTime.getElem? (encA := eAugNode) hns hi
      have hleafLike : ∀ {β : Type} (encB : β ↪ List Bool),
          ComputableInPolyTime
            (fun p : (((AugDag × DagCache) × GateDescState) ×
                (ℕ × ℕ × ℕ × List OutCont)) × β =>
              (Sum.inr (some (p.1.2.2.1, 0, p.1.2.2.2.1), p.1.2.2.2.2) : GateDescState))
            (encProd encC encB) eGateDescState := fun encB => by
        have hp := fst encC encB
        exact (sumInr encL encR).comp
          (((optionSome (encProd encUnary (encProd encNat encNat))).comp
            ((hi.comp hp).prod ((const 0).prod (hg.comp hp)))).prod (hks.comp hp))
      have hbody := optionElimPair hget (const (encOut := eGateDescState) (.inr (none, [])))
        ((eAugNodeData_elim_polyTime
          -- leaf
          (hleafLike (encProd encNat encCode))
          -- gen
          (hleafLike (encProd encNat (encProd eAugFamily encNat)))
          -- comp
          (by
            poly_fields ⟨hp, hn, hd, hc⟩ from
              encProd encC (encProd encNat (encProd encUnary encUnary))
            have hf' := hf.comp hp; have hg' := hg.comp hp; have hks' := hks.comp hp
            have hK2 := hK'.comp hp
            have hsc := dagCache_size_polyTime hK2 hc
            have hoc := dagCache_outputCount_polyTime hK2 hc
            exact ite_decide (binary_lt' hg' hsc)
              ((sumInl encL encR).comp (hf'.prod (hc.prod (hg'.prod hks'))))
              ((sumInl encL encR).comp (hf'.prod (hd.prod ((binary_sub' hg' hsc).prod
                (cons' (eOutCont_compC_polyTime hf' hc hn hsc hoc) hks'))))))
          -- append
          (by
            poly_fields ⟨hp, hn, hc, hd⟩ from
              encProd encC (encProd encNat (encProd encUnary encUnary))
            have hf' := hf.comp hp; have hg' := hg.comp hp; have hks' := hks.comp hp
            have hsc := dagCache_size_polyTime (hK'.comp hp) hc
            exact ite_decide (binary_lt' hg' hsc)
              ((sumInl encL encR).comp (hf'.prod (hc.prod (hg'.prod hks'))))
              ((sumInl encL encR).comp (hf'.prod (hd.prod ((binary_sub' hg' hsc).prod
                (cons' (eOutCont_shift_polyTime hn hsc) hks'))))))
          -- replicate
          (by
            poly_fields ⟨hp, hn, hk, hc⟩ from
              encProd encC (encProd encNat (encProd encNat encUnary))
            have hf' := hf.comp hp; have hg' := hg.comp hp; have hks' := hks.comp hp
            have hsc := dagCache_size_polyTime (hK'.comp hp) hc
            have hq' := binary_div' hg' hsc
            have hr' := binary_mod' hg' hsc
            exact (bool_and' (binary_lt' (const 0) hsc) (binary_lt' hq' hk)).ite
              ((sumInl encL encR).comp (hf'.prod (hc.prod (hr'.prod
                (cons' (eOutCont_rep_polyTime hn hsc hk hq') hks')))))
              (const (encOut := eGateDescState) (.inr (none, []))))
          -- parallel
          (by
            poly_fields ⟨hp, hn, hpp, ha', hb'⟩ from
              encProd encC (encProd encNat (encProd encNat (encProd encUnary encUnary)))
            have hf' := hf.comp hp; have hg' := hg.comp hp; have hks' := hks.comp hp
            have hsa := dagCache_size_polyTime (hK'.comp hp) ha'
            exact ite_decide (binary_lt' hg' hsa)
              ((sumInl encL encR).comp (hf'.prod (ha'.prod (hg'.prod
                (cons' (eOutCont_parL_polyTime hn hpp) hks')))))
              ((sumInl encL encR).comp (hf'.prod (hb'.prod ((binary_sub' hg' hsa).prod
                (cons' (eOutCont_parR_polyTime hn hpp hsa) hks'))))))
          -- wire
          (const (encOut := eGateDescState) (.inr (none, [])))
          -- subst
          (hleafLike (encProd encNat (encProd encNat eSubstExpr)))
          -- pi
          (by
            poly_fields ⟨hp, hn, hk, hfam⟩ from
              encProd encC (encProd encNat (encProd encNat eAugFamily))
            have hi' := hi.comp hp; have hg' := hg.comp hp; have hks' := hks.comp hp
            have htot := augFamily_sizeSum_polyTime hfam hk
            have ht := dagLocate_polyTime hfam hk hg'
              (augFamily_sizeSum_polyTime (fst eAugFamily encNat) (snd eAugFamily encNat))
            have hsOff := augFamily_sizeSum_polyTime hfam ht
            exact ite_decide (binary_lt' hg' htot)
              ((sumInr encL encR).comp
                (((optionSome (encProd encUnary (encProd encNat encNat))).comp
                  (hi'.prod (ht.prod (binary_sub' hg' hsOff)))).prod
                  (cons' (eOutCont_shift_polyTime hn hsOff) hks')))
              (const (encOut := eGateDescState) (.inr (none, []))))
          -- balanced
          (by
            let encB := encProd encC
              (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat eAugFamily))))
            poly_fields ⟨hp, hn, hop, hunit, hk, hfam⟩ from encB
            have hf' := hf.comp hp; have hi' := hi.comp hp; have hg' := hg.comp hp
            have hks' := hks.comp hp
            have hsop := dagCache_size_polyTime (hK'.comp hp) hop
            have hbal := balGateRun_polyTime hn hsop hfam hf' hi' (dagBalFuel_polyTime hk)
              (const 0) hk hg' hks'
            have hmatch := sumElimPair (fst' hbal)
              -- inl (lo', g')
              (by
                poly_fields ⟨hq2, hpg⟩ from encProd encB (encProd encNat encNat)
                exact (sumInr encL encR).comp
                  (((optionSome (encProd encUnary (encProd encNat encNat))).comp
                    ((hi'.comp hq2).prod hpg)).prod ((snd' hbal).comp hq2)))
              -- inr g'
              (by
                poly_fields ⟨hq2, hg2⟩ from encProd encB encNat
                exact (sumInl encL encR).comp
                  ((hf'.comp hq2).prod ((hop.comp hq2).prod (hg2.prod ((snd' hbal).comp hq2)))))
            exact ite_decide (binary_eq' hk (const 0))
              ((sumInl encL encR).comp (hf'.prod (hunit.prod (hg'.prod hks'))))
              hmatch)
          -- propagate
          (hleafLike encNat)).comp
          ((fst encC eAugNode).prod (augNodeToData_polyTime (snd encC eAugNode))))
      exact ite_decide (binary_eq' (unary_to_binary.comp hfuel) (const 0))
        (const (encOut := eGateDescState) (.inr (none, []))) hbody)
    -- inr done
    ((sumInr encL encR).comp (snd encQ encR))
  refine hres.of_enc_eq fun q => ?_
  apply congrArg eGateDescState
  rcases q with ⟨⟨D, K⟩, st⟩
  cases st with
  | inr done => rfl
  | inl x =>
    rcases x with ⟨fuel, i, g, ks⟩
    cases fuel with
    | zero => simp [gateDescStep]
    | succ f =>
      simp only [Function.comp_apply, gateDescStep, Sum.elim_inl, Nat.succ_ne_zero,
        ↓reduceIte, Nat.add_sub_cancel, Bool.and_eq_true, decide_eq_true_eq]
      cases hnd : D.nodes[i]? with
      | none => rfl
      | some nd =>
        cases nd with
        | balanced _ op unit k fam =>
          simp only [Option.elim_some, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
            Sum.elim_inl, Sum.elim_inr]
          cases balGateRun _ (K.size op) fam f i (dagBalFuel k) 0 k g ks with
          | mk res ks' => cases res <;> rfl
        | _ => rfl

private def gateDescStateOk (L U B : ℕ) : GateDescState → Prop
  | .inl (f, i, g, ks) => f ≤ U ∧ i ≤ U ∧ g.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .inr (none, ks) => ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .inr (some (il, sub, gl), ks) =>
    il ≤ U ∧ sub.size ≤ B ∧ gl.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k

private theorem balGateRun_ok (n sop : ℕ) (fam : AugFamily) (f bn bf lo len g : ℕ)
    (ks : List OutCont) {L U B : ℕ}
    (hf : f ≤ U) (hbn : bn ≤ U) (hbf : bf ≤ U)
    (hn : n.size ≤ B) (hll : 2 * (lo + len).size + (eAugFamily fam).length + sop.size + 30 ≤ B)
    (hg : g.size ≤ B) (hlen : ks.length ≤ L) (hks : ∀ k ∈ ks, outContOk U B k) :
    match balGateRun n sop fam f bn bf lo len g ks with
    | (.inl (lo', g'), ks') =>
      lo'.size ≤ B ∧ g'.size ≤ B ∧ ks'.length ≤ L + bf ∧ ∀ k ∈ ks', outContOk U B k
    | (.inr g', ks') =>
      g'.size ≤ B ∧ ks'.length ≤ L + bf ∧ ∀ k ∈ ks', outContOk U B k := by
  have hinv (s : ℕ) : balGateBound (L + s) U B (lo + len).size
      ((balGateStep ((n, sop, fam), (f, bn)))^[s] (.inl (bf, lo, len, g, ks))) := by
    induction s with
    | zero => exact ⟨hbf, le_rfl, hg, hlen, hks⟩
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact balGateBound.descend hf hbn hn hll ih
  have hfin := hinv bf
  unfold balGateRun
  cases hst : (balGateStep ((n, sop, fam), (f, bn)))^[bf] (.inl (bf, lo, len, g, ks)) with
  | inl _ => exact ⟨by simp, by simp, by simp, by simp⟩
  | inr r =>
    rw [hst] at hfin
    rcases r with ⟨res, ks'⟩
    cases res with
    | inl p => exact hfin
    | inr g' => exact hfin

private theorem gateDescStep_ok (D : AugDag) (K : DagCache) {L U B : ℕ}
    (hU : (encList eAugNode D.nodes).length + 4 ≤ U)
    (hB : 3 * (encList eAugNode D.nodes).length + (eDagCache K).length + 30 ≤ B)
    {st : GateDescState} (hok : gateDescStateOk L U B st) :
    gateDescStateOk (L + U) U B (gateDescStep (D, K) st) := by
  cases st with
  | inr r =>
    rcases r with ⟨opt, ks⟩
    cases opt with
    | none => obtain ⟨h1, h2⟩ := hok; exact ⟨by omega, h2⟩
    | some p => obtain ⟨h1, h2, h3, h4, h5⟩ := hok; exact ⟨h1, h2, h3, by omega, h5⟩
  | inl x =>
    rcases x with ⟨fuel, i, g, ks⟩
    obtain ⟨hf, hi, hg, hlen, hks⟩ := hok
    cases fuel with
    | zero => exact ⟨by simp, by simp⟩
    | succ f =>
      dsimp only [gateDescStep]
      cases hnd : D.nodes[i]? with
      | none => exact ⟨by simp, by simp⟩
      | some nd =>
        have hfields := (payload_le_length_eAugNode _).trans
          (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd))
        cases nd with
        | leaf | gen | subst | propagate => exact ⟨hi, by simp, hg, by omega, hks⟩
        | wire => exact ⟨by simp, by simp⟩
        | pi n k fam =>
          dsimp only at hfields
          dsimp only
          split_ifs with hpi
          · have hmsEq : memberSizeSum fam =
                dagPrefix (fun c => c.1.length) (DagCodeFamily.member fam) :=
              funext (DagCodeFamilySums.memberSizeSum_eq fam)
            have hloc := Dag.dagLocate_prefix (q := fun c => c.1.length)
              (B := DagCodeFamily.member fam) (by rwa [← hmsEq])
            have htLt : dagLocate (memberSizeSum fam) k g < k := by rw [hmsEq]; exact hloc.1
            have hmsLe : memberSizeSum fam (dagLocate (memberSizeSum fam) k g) ≤ g := by
              rw [hmsEq]; exact hloc.2.1
            refine ⟨hi, (Nat.size_le_size (le_of_lt htLt)).trans (by omega),
              (Nat.size_le_size (Nat.sub_le _ _)).trans hg, outContOk.cons (by omega) hks ?_⟩
            exact ⟨by omega, (Nat.size_le_size hmsLe).trans hg⟩
          · exact ⟨by simp, by simp⟩
        | comp n d c =>
          dsimp only at hfields
          have hsc := size_dagCache_size_le K c
          have hoc := size_dagCache_outputCount_le K c
          dsimp only; split_ifs
          · exact ⟨by omega, by omega, hg, by omega, hks⟩
          · refine ⟨by omega, by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans hg,
              outContOk.cons (by omega) hks ?_⟩
            exact ⟨by omega, by omega, by omega, by omega, by omega⟩
        | append n c d =>
          dsimp only at hfields
          have hsc := size_dagCache_size_le K c
          dsimp only; split_ifs
          · exact ⟨by omega, by omega, hg, by omega, hks⟩
          · refine ⟨by omega, by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans hg,
              outContOk.cons (by omega) hks ?_⟩
            exact ⟨by omega, by omega⟩
        | replicate n k c =>
          dsimp only at hfields
          have hsc := size_dagCache_size_le K c
          dsimp only; split_ifs
          · refine ⟨by omega, by omega, (Nat.size_le_size (Nat.mod_le _ _)).trans hg,
              outContOk.cons (by omega) hks ?_⟩
            exact ⟨by omega, by omega, by omega,
                (Nat.size_le_size (Nat.div_le_self _ _)).trans hg⟩
          · exact ⟨by simp, by simp⟩
        | parallel n p a b =>
          dsimp only at hfields
          have hsa := size_dagCache_size_le K a
          dsimp only; split_ifs
          · refine ⟨by omega, by omega, hg, outContOk.cons (by omega) hks ?_⟩
            exact ⟨by omega, by omega⟩
          · refine ⟨by omega, by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans hg,
              outContOk.cons (by omega) hks ?_⟩
            exact ⟨by omega, by omega, by omega⟩
        | balanced n op unit k fam =>
          dsimp only at hfields
          have hbf := dagBalFuel_le_size_add_two k
          have hsop := size_dagCache_size_le K op
          dsimp only
          split_ifs
          · exact ⟨by omega, by omega, hg, by omega, hks⟩
          · have hbr := balGateRun_ok n (K.size op) fam f i (dagBalFuel k) 0 k g ks
              (by omega) hi (by omega) (by omega) (by simp only [Nat.zero_add]; omega) hg hlen hks
            cases hres : balGateRun n (K.size op) fam f i (dagBalFuel k) 0 k g ks with
            | mk res ks' =>
              rw [hres] at hbr
              cases res with
              | inl p =>
                rcases p with ⟨lo', g'⟩
                obtain ⟨h1, h2, h3, h4⟩ := hbr
                exact ⟨hi, h1, h2, by omega, h4⟩
              | inr g' =>
                obtain ⟨h1, h2, h3⟩ := hbr
                exact ⟨by omega, by omega, h1, by omega, h3⟩

private theorem length_eGateDescState_le {L U B : ℕ} {st : GateDescState}
    (hok : gateDescStateOk L U B st) :
    (eGateDescState st).length ≤ 6 * U + 6 * B + L * (20 * U + 40 * B + 41) + 16 := by
  cases st with
  | inl x =>
    rcases x with ⟨f, i, g, ks⟩
    obtain ⟨hf, hi, hg, hlen, hmem⟩ := hok
    have hks := length_outConts_le hlen hmem
    enc_len [eGateDescState, length_encNat_eq_size]
  | inr r =>
    rcases r with ⟨opt, ks⟩
    cases opt with
    | none =>
      have hks := length_outConts_le hok.1 hok.2
      enc_len [eGateDescState, encOption_none]
    | some p =>
      rcases p with ⟨il, sub, gl⟩
      obtain ⟨hil, hsub, hgl, hlen, hmem⟩ := hok
      have hks := length_outConts_le hlen hmem
      enc_len [eGateDescState, encOption_some, length_encNat_eq_size]

private theorem gateLeafLookup_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {i sub g : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hsub : ComputableInPolyTime sub encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => gateLeafLookup (D x) (i x) (sub x) (g x))
      encIn (encOption encGate) := by
  have hns := augDag_nodes_polyTime hD
  have hget := ComputableInPolyTime.getElem? (encA := eAugNode) hns hi
  have hnone : ComputableInPolyTime (fun _ : γ => (none : Option (Circuits.Boolean.Op × List ℕ)))
      encIn (encOption encGate) := const none
  have hres := optionElimPair hget hnone
    ((eAugNodeData_elim_polyTime
      -- leaf
      (by
        poly_fields ⟨hp, _, hcd⟩ from encProd encIn (encProd encNat encCode)
        exact listGetElem?_binary (fst' hcd) (hg.comp hp))
      -- gen
      (by
        poly_fields ⟨hp, hpay⟩ from encProd encIn (encProd encNat (encProd eAugFamily encNat))
        have hmem := augFamily_memberCode_polyTime (fst' (snd' hpay)) (snd' (snd' hpay))
        exact listGetElem?_binary (fst' hmem) (hg.comp hp))
      -- comp, append, replicate, parallel, wire
      (const (encOut := encOption encGate) none)
      (const (encOut := encOption encGate) none)
      (const (encOut := encOption encGate) none)
      (const (encOut := encOption encGate) none)
      (const (encOut := encOption encGate) none)
      -- subst
      (by
        have hp := fst encIn (encProd encNat (encProd encNat eSubstExpr))
        exact listGetElem?_binary
          (const (encOut := encList encGate) [(.const false, []), (.const true, [])])
          (hg.comp hp))
      -- pi
      (by
        poly_fields ⟨hp, _, _, hfam⟩ from encProd encIn (encProd encNat (encProd encNat eAugFamily))
        have hmem := augFamily_memberCode_polyTime hfam (hsub.comp hp)
        exact listGetElem?_binary (fst' hmem) (hg.comp hp))
      -- balanced
      (by
        poly_fields ⟨hp, _, _, _, _, hfam⟩ from
          encProd encIn
            (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat eAugFamily))))
        have hmem := augFamily_memberCode_polyTime hfam (hsub.comp hp)
        exact listGetElem?_binary (fst' hmem) (hg.comp hp))
      -- propagate
      (by
        poly_fields ⟨hp, hcnt⟩ from encProd encIn encNat
        have hg' := hg.comp hp
        have hg1 := binary_sub' hg' (const 1)
        have hj := binary_div' hg1 (const 2)
        have h2c := binary_mul' (const 2) hcnt
        have h2j := binary_mul' (const 2) hj
        have hgAnd := (optionSome encGate).comp ((const (encOut := encOp) .and).prod
          (cons' (binary_add' hcnt hj) (cons' (binary_add' h2c h2j) (const []))))
        have hgOr := (optionSome encGate).comp ((const (encOut := encOp) .or).prod
          (cons' hj (cons' (binary_add' (binary_add' h2c h2j) (const 1)) (const []))))
        exact ite_decide (binary_eq' hg' (const 0))
          (const (encOut := encOption encGate) (some (.const false, [])))
          (ite_decide (binary_lt' hg' (binary_add' (const 1) h2c))
            (ite_decide (binary_eq' (binary_mod' hg1 (const 2)) (const 0)) hgAnd hgOr)
            (const none)))).comp
      ((fst encIn eAugNode).prod (augNodeToData_polyTime (snd encIn eAugNode))))
  refine hres.of_enc_eq fun x => ?_
  apply congrArg (encOption encGate)
  dsimp only [Function.comp_apply, gateLeafLookup]
  cases hnd : (D x).nodes[i x]? with
  | none => rfl
  | some nd =>
    cases nd <;>
      simp only [Option.elim_some, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
        Sum.elim_inl, Sum.elim_inr]
    all_goals rfl

private theorem outRetGet_polyTime {γ : Type} {encIn : γ ↪ List Bool} {st : γ → OutState}
    (hst : ComputableInPolyTime st encIn eOutState) :
    ComputableInPolyTime (fun x => outRetGet (st x)) encIn encNat := by
  have hres := (eOutState_elim_polyTime
    (const (encOut := encNat) 0)
    (by
      have hp := snd encIn (encProd (encOption encNat) (encList eOutCont))
      exact ((listIsEmpty' eOutCont).comp (snd' hp)).ite
        ((optionGetD encNat).comp ((fst' hp).prod (const 0)))
        (const 0))
    (const 0)).comp (id'.prod hst)
  refine hres.of_enc_eq fun x => ?_
  apply congrArg encNat
  dsimp only [Function.comp_apply, outRetGet]
  cases st x with
  | fail => rfl
  | call _ _ _ _ => rfl
  | ret val ks =>
    cases val with
    | none => cases ks <;> simp [eOutState_elim, eOutState_toSum]
    | some w => cases ks <;> simp [eOutState_elim, eOutState_toSum]

/-- Polynomial-time computability of `gateDescBounded` in unary `steps`, `fuel`, `i` and binary
`g`. -/
theorem gateDescBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {steps fuel i g : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => gateDescBounded (D x) (K x) (steps x) (fuel x) (i x) (g x))
      encIn (encOption encGate) := by
  let encL := encProd encUnary (encProd encUnary (encProd encNat (encList eOutCont)))
  let encR := encProd (encOption (encProd encUnary (encProd encNat encNat))) (encList eOutCont)
  let U : γ → ℕ := fun x => (encList eAugNode (D x).nodes).length + fuel x + i x + 4
  let B : γ → ℕ := fun x =>
    3 * (encList eAugNode (D x).nodes).length + (eDagCache (K x)).length + (g x).size + 30
  have hst0 : ComputableInPolyTime
      (fun x => (Sum.inl (fuel x, i x, g x, []) : GateDescState)) encIn eGateDescState :=
    (sumInl encL encR).comp (hfuel.prod (hi.prod (hg.prod (const []))))
  have hiter := (iterateWith_spec
    (step := fun p st => gateDescStep p st) (hD.prod hK) hfuel hst0 gateDescStep_polyTime
    (fun x s st => gateDescStateOk (s * U x) (U x) (B x) st)
    (fun x => ⟨by dsimp only [U]; omega, by dsimp only [U]; omega,
      by dsimp only [B]; omega, by simp, by simp⟩)
    (fun x s st _ hok => by
      have hstep := gateDescStep_ok (D x) (K x) (by dsimp only [U]; omega)
        (by dsimp only [B]; omega) hok
      have heq : s * U x + U x = (s + 1) * U x := by ring
      rwa [heq] at hstep)
    (size := fun x =>
      6 * U x + 6 * B x + (fuel x * U x) * (20 * U x + 40 * B x + 41) + 16)
    (by
      have hfPB := hfuel.polyBounded
      have hiPB := hi.polyBounded
      have hgPB := (binary_size.comp hg).polyBounded
      have hUPB : PolyBounded (fun x => (encIn x).length) U :=
        (((augDag_nodes_polyTime hD).polyBounded_length.add hfPB).add hiPB).add
          (PolyBounded.const 4)
      have hBPB : PolyBounded (fun x => (encIn x).length) B :=
        ((((PolyBounded.const 3).mul (augDag_nodes_polyTime hD).polyBounded_length).add
          hK.polyBounded_length).add hgPB).add (PolyBounded.const 30)
      exact ((((PolyBounded.const 6).mul hUPB).add ((PolyBounded.const 6).mul hBPB)).add
        ((hfPB.mul hUPB).mul
          ((((PolyBounded.const 20).mul hUPB).add ((PolyBounded.const 40).mul hBPB)).add
            (PolyBounded.const 41)))).add (PolyBounded.const 16))
    (fun x s st hs hok => by
      have hle := length_eGateDescState_le hok
      have hmul1 : s * U x ≤ fuel x * U x := Nat.mul_le_mul_right _ hs
      have hmul2 : (s * U x) * (20 * U x + 40 * B x + 41) ≤
          (fuel x * U x) * (20 * U x + 40 * B x + 41) :=
        Nat.mul_le_mul_right _ hmul1
      exact hle.trans (Nat.add_le_add_right (Nat.add_le_add_left hmul2 _) _))).1
  have hres := sumElimPair hiter (const (encOut := encOption encGate) none)
    (by
      let enc1 := encProd encIn encR
      poly_fields ⟨hp1, hr1⟩ from enc1
      exact optionElimPair (fst' hr1) (const (encOut := encOption encGate) none)
        (by
          let enc2 := encProd enc1 (encProd encUnary (encProd encNat encNat))
          poly_fields ⟨hp2, htgt⟩ from enc2
          have hD2 := hD.comp (hp1.comp hp2)
          have hK2 := hK.comp (hp1.comp hp2)
          have hsteps2 := hsteps.comp (hp1.comp hp2)
          have hks2 := (snd' hr1).comp hp2
          have hlk := gateLeafLookup_polyTime hD2 (fst' htgt) (fst' (snd' htgt))
            (snd' (snd' htgt))
          exact optionMapPair hlk
            (by
              poly_fields ⟨hp3, hgt3⟩ from encProd enc2 encGate
              have hws := mapWithInput (snd' hgt3)
                (f := fun p w =>
                  outRetGet (outRun (D p.1.1.1) (K p.1.1.1)
                    (dagWireCap (D p.1.1.1) (K p.1.1.1)) (steps p.1.1.1)
                    (.ret (some w) p.1.1.2.2)))
                (by
                  poly_fields ⟨hp4, hw4⟩ from encProd (encProd enc2 encGate) encNat
                  have hD4 := hD2.comp (hp3.comp hp4)
                  have hK4 := hK2.comp (hp3.comp hp4)
                  have hst4 := eOutState_ret_polyTime ((optionSome encNat).comp hw4)
                    (hks2.comp (hp3.comp hp4))
                  exact outRetGet_polyTime (outRun_polyTime hD4 hK4
                    (dagWireCap_polyTime hD4 hK4) (hsteps2.comp (hp3.comp hp4)) hst4))
              exact (fst' hgt3).prod hws)))
  refine hres.of_enc_eq fun x => ?_
  apply congrArg (encOption encGate)
  dsimp only [Function.comp_apply, gateDescBounded]
  cases (gateDescStep (D x, K x))^[fuel x] (.inl (fuel x, i x, g x, [])) with
  | inl _ => rfl
  | inr r =>
    rcases r with ⟨opt, ks⟩
    cases opt with
    | none => rfl
    | some p =>
      rcases p with ⟨il, sub, gl⟩
      simp only [Sum.elim_inr, Option.elim_some]

end GateDescBounded

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
