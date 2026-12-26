/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict Oracle-PPT Handler Certificates for `hComMulHybridWord`

Internal proof-support module consumed by the downstream strict-PPT protocol certificate for
`hComMulWordProtocol` (#1212). Certifies `hComMulPartyHandleWord`, `hComMulNetP0Word`,
`hComMulNetP1Word`, and `hComMulNetHandleWord` as uniform strict oracle PPT over
`hetMultiPartyInterface HComMulSimWord.hcomMulSubPartyPort`, using named context records
(`MulPartyCtx`, `MulNetCtx`) and `IsOraclePPTOn.finite_cases` over constructor tags.

## Scope and guarantees

All certificates operate in this library's two-party, static-corruption, pull-based word-port UC
model (`UC.WordInterface`, `UC.PPT`, `UC.PPT.HetMultiSession`). This module proves uniform strict
oracle-PPT computability of the party and outer-network handlers; state-growth bounds, request-cost
budgets, and the composed `Protocol.IsPPT` certificate for `hComMulWordProtocol` follow downstream
under #1212. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.encMulPartyCall`, `encMulPartyOut`,
  `encMulNetCall`, `encMulNetOut`: named handler input/output encodings.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.oppt_hComMulPartyHandleWord`: uniform strict
  oracle-PPT certificate for `hComMulPartyHandleWord`.
* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.oppt_hComMulNetHandleWord`: uniform strict
  oracle-PPT certificate for the combined outer-network handler `hComMulNetHandleWord`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString HComMulSimWord

/-! ### Named handler call/output encodings -/

/-- Encoded input `(param, state, (party, input))` for `oppt_hComMulPartyHandleWord`. -/
noncomputable abbrev encMulPartyCall :
    ((PPTParam 2 × HComMulHybridWordState) × (Fin 2 × HComMulInput)) ↪ List Bool :=
  encProd (encProd (encPPTParam 2) encHComMulHybridWordState) hcomMulPartyPort.query

/-- Encoded output `(reply, state)` for `oppt_hComMulPartyHandleWord`. -/
abbrev encMulPartyOut : (Option HComMulOutput × HComMulHybridWordState) ↪ List Bool :=
  encProd hcomMulPartyPort.reply encHComMulHybridWordState

/-- Encoded input `(param, state, query)` for `oppt_hComMulNetHandleWord`. -/
noncomputable abbrev encMulNetCall :
    ((PPTParam 2 × HComMulHybridWordState) × MulNetQ) ↪ List Bool :=
  encProd (encProd (encPPTParam 2) encHComMulHybridWordState) mulNetPort.query

/-- Encoded output `(reply, state)` for `oppt_hComMulNetHandleWord`. -/
abbrev encMulNetOut : (MulNetR × HComMulHybridWordState) ↪ List Bool :=
  encProd mulNetPort.reply encHComMulHybridWordState

/-! ### Party-port handler (`hComMulPartyHandleWord`) -/

private structure MulInArgs : Type where
  idA : ℕ := 0
  idB : ℕ := 0
  idD : ℕ := 0
  bit : Bool := false
  ids : List ℕ := []
  sp : MulSpec := ⟨0, 0, 0, 0⟩

private dec_structure encMulInArgs mulInArgsDecoder : MulInArgs where
  idA : Decoder.nat,
  idB : Decoder.nat,
  idD : Decoder.nat,
  bit : Decoder.bool,
  ids : (Decoder.list Decoder.nat),
  sp : mulSpecDecoder

private structure MulPartyCtx : Type where
  c : ℕ
  lim : ℕ
  party : Fin 2
  args : MulInArgs
  st : HComMulHybridWordState

private dec_structure encMulPartyCtx mulPartyCtxDecoder : MulPartyCtx where
  c : Decoder.nat,
  lim : Decoder.unary,
  party : (WordPort.finDecoder 2),
  args : mulInArgsDecoder,
  st : hcomMulHybridWordStateDecoder

private def hcomMulInTag (x : HComMulInput) : Fin 8 :=
  encHComMulInput_elim x (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3)
    (fun _ => 4) (fun _ => 5) (fun _ => 6) (fun _ => 7)

private def hcomMulInArgs (x : HComMulInput) : MulInArgs :=
  encHComMulInput_elim x
    (fun p => { idA := p.1, bit := p.2 })
    (fun ids => { ids := ids })
    (fun id => { idA := id })
    (fun ids => { ids := ids })
    (fun p => { idA := p.1, idB := p.2.1, idD := p.2.2 })
    (fun p => { idA := p.1, idB := p.2.1, idD := p.2.2 })
    (fun p => { idA := p.1, sp := p.2 })
    (fun id => { idA := id })

private theorem computable_hcomMulInTag :
    ComputableInPolyTime hcomMulInTag encHComMulInput (encFinEnum (Fin 8)) :=
  ((encHComMulInput_elim_polyTime (encP := encUnit) (encE := encFinEnum (Fin 8))
    (g0 := fun _ => 0) (g1 := fun _ => 1) (g2 := fun _ => 2) (g3 := fun _ => 3)
    (g4 := fun _ => 4) (g5 := fun _ => 5) (g6 := fun _ => 6) (g7 := fun _ => 7)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun x => by cases x <;> rfl

private theorem computable_hcomMulInArgs :
    ComputableInPolyTime hcomMulInArgs encHComMulInput encMulInArgs := by
  refine ((encHComMulInput_elim_polyTime (encP := encUnit) (encE := encMulInArgs)
    (g0 := fun p => { idA := p.2.1, bit := p.2.2 })
    (g1 := fun p => { ids := p.2 })
    (g2 := fun p => { idA := p.2 })
    (g3 := fun p => { ids := p.2 })
    (g4 := fun p => let q := p.2; { idA := q.1, idB := q.2.1, idD := q.2.2 })
    (g5 := fun p => let q := p.2; { idA := q.1, idB := q.2.1, idD := q.2.2 })
    (g6 := fun p => { idA := p.2.1, sp := p.2.2 })
    (g7 := fun p => { idA := p.2 })
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun x => by cases x <;> rfl
  all_goals realize_ppt

private theorem oppt_party_fwd (cond : MulPartyCtx → Bool) (q : MulPartyCtx → HComAndInput)
    (hc : ComputableInPolyTime cond encMulPartyCtx encBool)
    (hq : ComputableInPolyTime q encMulPartyCtx encHComAndInput) :
    IsOraclePPTOn encMulPartyCtx encMulPartyOut fun x =>
      mulLow x.lim (if cond x then do
        let out ← qHComAnd x.party (q x)
        pure (out.map HComAndOutput.toMul, x.st)
      else pure (none, x.st)) :=
  mulPartyIface.isOraclePPTOn_lowerWith_cond hc
    (mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qHComAnd (lim := MulPartyCtx.lim) (party := MulPartyCtx.party)
        (by realize_ppt) (by realize_ppt) hq)
      (mulPartyIface.isOraclePPTOn_lowerWith_pure (eb := encMulPartyOut)
        (f := fun z : MulPartyCtx × Option HComAndOutput =>
          (z.2.map HComAndOutput.toMul, z.1.st))
        (by realize_ppt)))
    (mulPartyIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_party_ignore (cond : MulPartyCtx → Bool) (q : MulPartyCtx → HComAndInput)
    (next : MulPartyCtx → HComMulHybridWordState)
    (hc : ComputableInPolyTime cond encMulPartyCtx encBool)
    (hq : ComputableInPolyTime q encMulPartyCtx encHComAndInput)
    (hn : ComputableInPolyTime next encMulPartyCtx encHComMulHybridWordState) :
    IsOraclePPTOn encMulPartyCtx encMulPartyOut fun x =>
      mulLow x.lim (if cond x then do
        let _ ← qHComAnd x.party (q x)
        pure (none, next x)
      else pure (none, x.st)) :=
  mulPartyIface.isOraclePPTOn_lowerWith_cond hc
    (mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qHComAnd (by realize_ppt) (by realize_ppt) hq)
      ((mulPartyIface.isOraclePPTOn_lowerWith_pure
        (ea := encProd encMulPartyCtx encOptAndOut) (lim := fun z => z.1.lim) (by realize_ppt))))
    (mulPartyIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))

private def partyBranch : Fin 8 → MulPartyCtx →
    ProbOracleComp MulPartySpec (Option HComMulOutput × HComMulHybridWordState)
  | 0 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.commit x.args.idA x.args.bit) x.st
  | 1 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.openLin x.args.ids) x.st
  | 2 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.queryCommit x.args.idA) x.st
  | 3 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.queryOpen x.args.ids) x.st
  | 4 => fun x =>
      hComMulPartyHandleWord x.c ∅ x.party (.proveAnd x.args.idA x.args.idB x.args.idD) x.st
  | 5 => fun x =>
      hComMulPartyHandleWord x.c ∅ x.party (.queryAnd x.args.idA x.args.idB x.args.idD) x.st
  | 6 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.reqMul x.args.idA x.args.sp) x.st
  | 7 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.queryMul x.args.idA) x.st

private theorem oppt_party_reqMul :
    IsOraclePPTOn encMulPartyCtx encMulPartyOut fun x => mulLow x.lim (partyBranch 6 x) := by
  have hib := computable_mulSpec_inBounds (eg := encMulPartyCtx)
    (c := fun x => x.c) (sp := fun x => x.args.sp) (by realize_ppt) (by realize_ppt)
  have hf : ComputableInPolyTime (fun x : MulPartyCtx =>
      ((none : Option HComMulOutput),
        if decide (x.args.idA < x.c) && x.args.sp.inBounds x.c then
          if x.party == 0 then
            if (x.st.p0.req.lookup x.args.idA).isNone then
              { x.st with p0 := { x.st.p0 with req := (x.args.idA, x.args.sp) :: x.st.p0.req } }
            else x.st
          else
            if (x.st.p1.req.lookup x.args.idA).isNone then
              { x.st with p1 := { x.st.p1 with req := (x.args.idA, x.args.sp) :: x.st.p1.req } }
            else x.st
        else x.st)) encMulPartyCtx encMulPartyOut := by realize_ppt
  refine (mulPartyIface.isOraclePPTOn_lowerWith_pure (lim := MulPartyCtx.lim) hf).congr
    fun ⟨c, _, i, a, s⟩ _ _ _ => ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i <;>
    simp only [partyBranch, hComMulPartyHandleWord, Finset.notMem_empty, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, beq_self_eq_true, h10] <;>
    split_ifs <;> first | rfl | contradiction

private theorem oppt_party_queryMul :
    IsOraclePPTOn encMulPartyCtx encMulPartyOut fun x => mulLow x.lim (partyBranch 7 x) := by
  have hf : ComputableInPolyTime (fun x : MulPartyCtx =>
      let out : Option HComMulOutput :=
        if decide (x.args.idA < x.c) then
          let sh := if x.party == 0 then x.st.p0.outShare.lookup x.args.idA
            else x.st.p1.outShare.lookup x.args.idA
          let ab := if x.party == 0 then x.st.p0.aborted.contains x.args.idA
            else x.st.p1.aborted.contains x.args.idA
          if sh.isSome then some (.mulShare x.args.idA (sh.getD false))
          else if ab then some .aborted else none
        else none
      (out, x.st)) encMulPartyCtx encMulPartyOut := by realize_ppt
  refine (mulPartyIface.isOraclePPTOn_lowerWith_pure (lim := MulPartyCtx.lim) hf).congr
    fun ⟨c, _, i, a, s⟩ _ _ _ => ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i <;> dsimp only [partyBranch, hComMulPartyHandleWord] <;>
    simp only [Finset.notMem_empty, ↓reduceIte, Fin.zero_eta, Fin.mk_one, h10]
  · by_cases h : a.idA < c <;> simp only [h, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true, beq_self_eq_true]
    cases s.p0.outShare.lookup a.idA <;> rfl
  · by_cases h : a.idA < c <;> simp only [h, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true, show ((1 : Fin 2) == 0) = false from rfl]
    cases s.p1.outShare.lookup a.idA <;> rfl

private theorem oppt_partyBranch (t : Fin 8) :
    IsOraclePPTOn encMulPartyCtx encMulPartyOut fun x => mulLow x.lim (partyBranch t x) := by
  fin_cases t
  · refine (oppt_party_ignore
      (fun x => decide (x.args.idA < x.c) &&
        (if x.party == 0 then x.st.p0.bits.lookup x.args.idA
          else x.st.p1.bits.lookup x.args.idA).isNone)
      (fun x => .commit x.args.idA x.args.bit)
      (fun x => if x.party == 0 then
          { x.st with p0 := { x.st.p0 with bits := (x.args.idA, x.args.bit) :: x.st.p0.bits } }
        else
          { x.st with p1 := { x.st.p1 with bits := (x.args.idA, x.args.bit) :: x.st.p1.bits } })
      (by realize_ppt) (by realize_ppt) (by realize_ppt)).congr fun ⟨_, _, i, _, _⟩ _ _ _ => by
        fin_cases i <;>
          simp only [partyBranch, hComMulPartyHandleWord, Finset.notMem_empty, ↓reduceIte] <;> rfl
  · have hall : ComputableInPolyTime
        (fun x : MulPartyCtx => x.args.ids.all (fun id => decide (id < x.c) &&
          ((if x.party == 0 then x.st.p0.bits else x.st.p1.bits).lookup id).isSome))
        encMulPartyCtx encBool :=
      ComputableInPolyTime.allWith
        (test := fun p : MulPartyCtx × ℕ => decide (p.2 < p.1.c) &&
          ((if p.1.party == 0 then p.1.st.p0.bits else p.1.st.p1.bits).lookup p.2).isSome)
        (par := id) (list := fun x : MulPartyCtx => x.args.ids)
        (by realize_ppt) .id' (by realize_ppt)
    refine (oppt_party_ignore _ (fun x => .openLin x.args.ids) (fun x => x.st)
      hall (by realize_ppt) (by realize_ppt)).congr fun ⟨_, _, i, _, _⟩ _ _ _ => by
        fin_cases i <;> simp [partyBranch, hComMulPartyHandleWord]
  · refine (oppt_party_fwd (fun x => decide (x.args.idA < x.c))
      (fun x => .queryCommit x.args.idA) (by realize_ppt) (by realize_ppt)).congr
      fun _ _ _ _ => by simp [partyBranch, hComMulPartyHandleWord]
  · have hall : ComputableInPolyTime
        (fun x : MulPartyCtx => x.args.ids.all (fun id => decide (id < x.c)))
        encMulPartyCtx encBool :=
      ComputableInPolyTime.allWith
        (test := fun p : MulPartyCtx × ℕ => decide (p.2 < p.1.c))
        (par := id) (list := fun x : MulPartyCtx => x.args.ids)
        (by realize_ppt) .id' (by realize_ppt)
    refine (oppt_party_fwd _ (fun x => .queryOpen x.args.ids) hall (by realize_ppt)).congr
      fun _ _ _ _ => by simp [partyBranch, hComMulPartyHandleWord]
  · refine (oppt_party_ignore
      (fun x =>
        let bits := if x.party == 0 then x.st.p0.bits else x.st.p1.bits
        decide (x.args.idA < x.c) && decide (x.args.idB < x.c) && decide (x.args.idD < x.c) &&
          (bits.lookup x.args.idA).isSome && (bits.lookup x.args.idB).isSome &&
          (bits.lookup x.args.idD).isSome)
      (fun x => .proveAnd x.args.idA x.args.idB x.args.idD) (fun x => x.st)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)).congr fun ⟨_, _, i, _, _⟩ _ _ _ => by
        fin_cases i <;>
          simp only [partyBranch, hComMulPartyHandleWord, Finset.notMem_empty, ↓reduceIte] <;> rfl
  · refine (oppt_party_fwd
      (fun x => decide (x.args.idA < x.c) && decide (x.args.idB < x.c) &&
        decide (x.args.idD < x.c))
      (fun x => .queryAnd x.args.idA x.args.idB x.args.idD)
      (by realize_ppt) (by realize_ppt)).congr fun _ _ _ _ => by
        simp [partyBranch, hComMulPartyHandleWord]
  · exact oppt_party_reqMul
  · exact oppt_party_queryMul

/-- `hComMulPartyHandleWord` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem oppt_hComMulPartyHandleWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn encMulPartyCall encMulPartyOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulPartyHandleWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2 x.1.2) := by
  have hcor : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × (Fin 2 × HComMulInput) =>
        decide (x.2.1 ∈ x.1.1.corrupted)) encMulPartyCall encBool :=
    computable_finset_mem (by realize_ppt) (by realize_ppt)
  have htag : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × (Fin 2 × HComMulInput) =>
        hcomMulInTag x.2.2) encMulPartyCall (encFinEnum (Fin 8)) :=
    computable_hcomMulInTag.comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have hargs := computable_hcomMulInArgs
  have hprep : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × (Fin 2 × HComMulInput) =>
        (⟨cap x.1.1.secParam, x.1.1.replyBound, x.2.1, hcomMulInArgs x.2.2, x.1.2⟩ : MulPartyCtx))
      encMulPartyCall encMulPartyCtx := by realize_ppt
  have hhon := IsOraclePPTOn.finite_cases htag
    (branch := fun t x => mulLow x.1.1.replyBound
      (partyBranch t ⟨cap x.1.1.secParam, x.1.1.replyBound, x.2.1, hcomMulInArgs x.2.2, x.1.2⟩))
    fun t => (oppt_partyBranch t).preprocess hprep
  have hskip : IsOraclePPTOn encMulPartyCall encMulPartyOut fun x =>
      mulLow x.1.1.replyBound (pure (none, x.1.2)) :=
    mulPartyIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)
  refine (mulPartyIface.isOraclePPTOn_lowerWith_cond hcor hskip hhon).congr
    fun ⟨⟨p, s⟩, ⟨i, inp⟩⟩ _ _ _ => ?_
  by_cases hi : i ∈ p.corrupted
  · simp [hComMulPartyHandleWord, hi]
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases inp <;>
      simp only [partyBranch, hcomMulInTag, hcomMulInArgs, encHComMulInput_elim,
        encHComMulInput_toSum, hComMulPartyHandleWord, Finset.notMem_empty, hi, ↓reduceIte] <;>
      rfl

/-! ### Shared outer-network context, `MulNetQ` dispatch, and branch combinators -/

private structure MulNetArgs : Type where
  mId : ℕ := 0
  j : ℕ := 0
  es : List Bool := []
  party : Fin 2 := 0

private dec_structure encMulNetArgs mulNetArgsDecoder : MulNetArgs where
  mId : Decoder.nat,
  j : Decoder.nat,
  es : Decoder.bits,
  party : (WordPort.finDecoder 2)

private structure MulNetCtx : Type where
  c : ℕ
  κ : ℕ
  lim : ℕ
  mId : ℕ
  j : ℕ
  es : List Bool
  st : HComMulHybridWordState

private dec_structure encMulNetCtx mulNetCtxDecoder : MulNetCtx where
  c : Decoder.nat,
  κ : Decoder.unary,
  lim : Decoder.unary,
  mId : Decoder.nat,
  j : Decoder.nat,
  es : Decoder.bits,
  st : hcomMulHybridWordStateDecoder

private def tagOf1 : Fin 7 → Fin 18
  | 0 => 0 | 1 => 11 | 2 => 12 | 3 => 13 | 4 => 14 | 5 => 15 | 6 => 16

private def tagOf2 : Fin 8 → Fin 18
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 7 | 6 => 8 | 7 => 10

private def mulNetQWireTag : MulNetQWire → Fin 18 :=
  Sum.elim
    (Sum.elim (fun p => tagOf1 p.1) (fun p => tagOf2 p.1))
    (Sum.elim (fun p => if p.1 then 9 else 6) (fun _ => 17))

private def mulNetQWireArgs : MulNetQWire → MulNetArgs :=
  Sum.elim
    (Sum.elim (fun p => { mId := p.2 }) (fun p => { mId := p.2.1, j := p.2.2 }))
    (Sum.elim
      (fun p => let q := p.2; { mId := q.1, j := q.2.1, es := q.2.2 })
      (fun p => { mId := p.1, party := p.2 }))

private def mulNetQTag (q : MulNetQ) : Fin 18 := mulNetQWireTag (mulNetQEquiv q)

private def mulNetQArgs (q : MulNetQ) : MulNetArgs := mulNetQWireArgs (mulNetQEquiv q)

private theorem computable_mulNetQTag :
    ComputableInPolyTime mulNetQTag encMulNetQ (encFinEnum (Fin 18)) := by
  have ht1 : ComputableInPolyTime tagOf1 (encFinEnum (Fin 7)) (encFinEnum (Fin 18)) := .of_finite _
  have ht2 : ComputableInPolyTime tagOf2 (encFinEnum (Fin 8)) (encFinEnum (Fin 18)) := .of_finite _
  have hw : ComputableInPolyTime mulNetQWireTag encMulNetQWire (encFinEnum (Fin 18)) := by
    realize_ppt [mulNetQWireTag]
  exact hw.comp (ComputableInPolyTime.of_eq fun _ => rfl)

private theorem computable_mulNetQArgs :
    ComputableInPolyTime mulNetQArgs encMulNetQ encMulNetArgs := by
  have hw : ComputableInPolyTime mulNetQWireArgs encMulNetQWire encMulNetArgs := by
    realize_ppt [mulNetQWireArgs]
  exact hw.comp (ComputableInPolyTime.of_eq fun _ => rfl)

private theorem ctx_c : ComputableInPolyTime MulNetCtx.c encMulNetCtx encNat := by realize_ppt
private theorem ctx_κ : ComputableInPolyTime MulNetCtx.κ encMulNetCtx encUnary := by realize_ppt
private theorem ctx_mId : ComputableInPolyTime MulNetCtx.mId encMulNetCtx encNat := by realize_ppt
private theorem ctx_j : ComputableInPolyTime MulNetCtx.j encMulNetCtx encNat := by realize_ppt
@[local fun_prop] private theorem ctx_K :
    ComputableInPolyTime (fun x => mulCheckReps x.κ) encMulNetCtx encUnary :=
  computable_mulCheckReps_unary ctx_κ

@[local fun_prop] private theorem ctx_jLtK :
    ComputableInPolyTime (fun x : MulNetCtx => decide (x.j < mulCheckReps x.κ))
      encMulNetCtx encBool := by
  have := ComputableInPolyTime.unary_to_binary.comp ctx_K
  realize_ppt

@[local fun_prop] private theorem ctx_esLenEqK :
    ComputableInPolyTime (fun x : MulNetCtx => x.es.length == mulCheckReps x.κ)
      encMulNetCtx encBool :=
  ComputableInPolyTime.beq (ComputableInPolyTime.length_bits_comp (by realize_ppt)) ctx_K

@[local fun_prop] private theorem ctx_req0 :
    ComputableInPolyTime (fun x : MulNetCtx => lookupMulReq x.c x.st.p0.req x.mId)
      encMulNetCtx encOptMulSpec :=
  computable_lookupMulReq ctx_c (by realize_ppt) ctx_mId

@[local fun_prop] private theorem ctx_req1 :
    ComputableInPolyTime (fun x : MulNetCtx => lookupMulReq x.c x.st.p1.req x.mId)
      encMulNetCtx encOptMulSpec :=
  computable_lookupMulReq ctx_c (by realize_ppt) ctx_mId

@[local fun_prop] private theorem ctx_xorU :
    ComputableInPolyTime (fun x : MulNetCtx => p0XorUWord x.st.p0 x.mId (mulCheckReps x.κ))
      encMulNetCtx encBool :=
  computable_p0XorUWord_with (by realize_ppt) ctx_mId ctx_K

@[local fun_prop] private theorem ctx_xorC :
    ComputableInPolyTime (fun x : MulNetCtx => p1XorCWord x.st.p1 x.mId (mulCheckReps x.κ))
      encMulNetCtx encBool :=
  computable_p1XorCWord_with (by realize_ppt) ctx_mId ctx_K

@[local fun_prop] private theorem ctx_xorV :
    ComputableInPolyTime (fun x : MulNetCtx => p1XorVWord x.st.p1 x.mId (mulCheckReps x.κ))
      encMulNetCtx encBool :=
  computable_p1XorVWord_with (by realize_ppt) ctx_mId ctx_K

private theorem ctx_linCheck {f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → List ℕ}
    (hf : ∀ {α : Type} {ea : α ↪ List Bool} {c κ mId j t : α → ℕ} {e : α → Bool},
      ComputableInPolyTime c ea encNat → ComputableInPolyTime κ ea encUnary →
      ComputableInPolyTime mId ea encNat → ComputableInPolyTime j ea encNat →
      ComputableInPolyTime t ea encUnary → ComputableInPolyTime e ea encBool →
      ComputableInPolyTime (fun x => f (c x) (κ x) (mId x) (j x) (t x) (e x)) ea encSlotList) :
    ComputableInPolyTime (fun p : (MulNetCtx × ℕ) × Bool =>
      f p.1.1.c p.1.1.κ p.1.1.mId p.1.1.j p.1.2 p.2)
      (encProd (encProd encMulNetCtx encUnary) encBool) encSlotList :=
  hf (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)

private theorem oppt_ack {α : Type} {ea : α ↪ List Bool} {lim : α → ℕ}
    {st : α → HComMulHybridWordState} (hst : ComputableInPolyTime st ea encHComMulHybridWordState) :
    IsOraclePPTOn ea encMulNetOut fun x => mulLow (lim x) (pure (.ack, st x)) :=
  mulPartyIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)

private theorem ctx_ack :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (pure (.ack, x.st)) :=
  oppt_ack (by realize_ppt)

private theorem ctx_chalNone :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (pure (.challenge none, x.st)) :=
  mulPartyIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)

private theorem oppt_beaver_commit_guard {α : Type} {ea : α ↪ List Bool} (party : Fin 2)
    (lim : α → ℕ) (st : α → HComMulHybridWordState)
    (cond : α → Bool) (openLin : α → List ℕ) (slot : α → ℕ)
    (val : α → Bool → Bool) (checkLin : α → Bool → List ℕ)
    (stOk : α → Bool → HComMulHybridWordState) (stAb : α → HComMulHybridWordState)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hst : ComputableInPolyTime st ea encHComMulHybridWordState)
    (hc : ComputableInPolyTime cond ea encBool)
    (ho : ComputableInPolyTime openLin ea encSlotList)
    (hs : ComputableInPolyTime slot ea encNat)
    (hv : ComputableInPolyTime (fun p : α × Bool => val p.1 p.2) (encProd ea encBool) encBool)
    (hchk : ComputableInPolyTime (fun p : α × Bool => checkLin p.1 p.2)
      (encProd ea encBool) encSlotList)
    (hok : ComputableInPolyTime (fun p : α × Bool => stOk p.1 p.2)
      (encProd ea encBool) encHComMulHybridWordState)
    (hab : ComputableInPolyTime stAb ea encHComMulHybridWordState) :
    IsOraclePPTOn ea encMulNetOut fun x => mulLow (lim x)
      (if cond x then do
        let o ← qHComAnd party (.queryOpen (openLin x))
        match o with
        | some (.openedLin _ b) =>
          let _ ← qHComAnd party (.commit (slot x) (val x b))
          let _ ← qHComAnd party (.openLin (checkLin x b))
          pure (.ack, stOk x b)
        | some .aborted => pure (.ack, stAb x)
        | _ => pure (.ack, st x)
      else pure (.ack, st x)) := by
  let eZ := encProd ea encOptAndOut
  have hpb : ComputableInPolyTime (fun z : α × Option HComAndOutput =>
      (z.1, (andOutOpenedBit z.2).getD false)) eZ (encProd ea encBool) := by realize_ppt
  have hlimZ : ComputableInPolyTime (fun z : α × Option HComAndOutput => lim z.1) eZ encUnary :=
    hlim.comp (.fst _ _)
  have hc1 : ComputableInPolyTime (fun p : α × Bool =>
      HComAndInput.commit (slot p.1) (val p.1 p.2))
      (encProd ea encBool) encHComAndInput := by realize_ppt
  have hc2 : ComputableInPolyTime (fun p : α × Bool =>
      HComAndInput.openLin (checkLin p.1 p.2))
      (encProd ea encBool) encHComAndInput := by realize_ppt
  have hcommit : IsOraclePPTOn (encProd ea encBool) encMulNetOut fun p => mulLow (lim p.1) (do
      let _ ← qHComAnd party (.commit (slot p.1) (val p.1 p.2))
      let _ ← qHComAnd party (.openLin (checkLin p.1 p.2))
      pure (.ack, stOk p.1 p.2)) :=
    mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qHComAnd (hlim.comp (.fst _ _)) (.const party) hc1)
      (mulPartyIface.isOraclePPTOn_lowerWith_bind
        (mulOppt_qHComAnd ((hlim.comp (.fst _ _)).comp (.fst _ _)) (.const party)
          (hc2.comp (.fst _ _)))
        (mulPartyIface.isOraclePPTOn_lowerWith_pure
          (ea := encProd (encProd (encProd ea encBool) encOptAndOut) encOptAndOut)
          (lim := fun w => lim w.1.1.1)
          ((ComputableInPolyTime.const (encOut := encMulNetR) MulNetR.ack).prod
            (hok.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))))
  have helse := mulPartyIface.isOraclePPTOn_lowerWith_pure (ea := eZ) (eb := encMulNetOut)
    (lim := fun z => lim z.1)
    (f := fun z => (MulNetR.ack, if andOutIsAborted z.2 then stAb z.1 else st z.1))
    (by realize_ppt)
  have hcont : IsOraclePPTOn eZ encMulNetOut fun z =>
      mulLow (lim z.1) (match z.2 with
        | some (.openedLin _ b) => do
          let _ ← qHComAnd party (.commit (slot z.1) (val z.1 b))
          let _ ← qHComAnd party (.openLin (checkLin z.1 b))
          pure (.ack, stOk z.1 b)
        | some .aborted => pure (.ack, stAb z.1)
        | _ => pure (.ack, st z.1)) :=
    (mulPartyIface.isOraclePPTOn_lowerWith_cond
      (c := fun z : α × Option HComAndOutput => (andOutOpenedBit z.2).isSome)
      (by realize_ppt) (hcommit.preprocess hpb) helse).congr
      fun ⟨_, o⟩ _ _ _ => by rcases o with _ | (_ | _ | _ | _) <;> rfl
  exact mulPartyIface.isOraclePPTOn_lowerWith_cond hc
    (mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qHComAnd hlim (.const party) (by realize_ppt)) hcont)
    (oppt_ack hst)

private theorem oppt_sendChal_cached
    (guard : MulNetCtx → Bool) (cached : MulNetCtx → Option (List Bool))
    (miss : MulNetCtx → ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState))
    (hg : ComputableInPolyTime guard encMulNetCtx encBool)
    (hc : ComputableInPolyTime cached encMulNetCtx (encSilentOption encBits))
    (hm : IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (miss x)) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (if guard x then match cached x with
        | some es => pure (.challenge (some es), x.st)
        | none => miss x
      else pure (.challenge none, x.st)) := by
  option_match_to_elim
  exact mulPartyIface.isOraclePPTOn_lowerWith_cond hg
    (mulPartyIface.isOraclePPTOn_lowerWith_optionCases encBits hc
      (mulPartyIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)) hm)
    ctx_chalNone

private theorem oppt_checkLoop_opt3 {α β γ : Type}
    {eα : α ↪ List Bool} {eβ : β ↪ List Bool} {eγ : γ ↪ List Bool}
    (d1 : α) (d2 : β) (d3 : γ)
    (cond : MulNetCtx → Bool)
    (o1 : MulNetCtx → Option α) (o2 : MulNetCtx → Option β) (o3 : MulNetCtx → Option γ)
    (loop : MulNetCtx → α → β → γ → ProbOracleComp MulPartySpec CheckLoopRes)
    (onPass onFail : MulNetCtx → HComMulHybridWordState)
    (hc : ComputableInPolyTime cond encMulNetCtx encBool)
    (ho1 : ComputableInPolyTime o1 encMulNetCtx (encOption eα))
    (ho2 : ComputableInPolyTime o2 encMulNetCtx (encOption eβ))
    (ho3 : ComputableInPolyTime o3 encMulNetCtx (encOption eγ))
    (hloop : IsOraclePPTOn encMulNetCtx encCheckLoopRes fun x =>
      mulLow x.lim (loop x ((o1 x).getD d1) ((o2 x).getD d2) ((o3 x).getD d3)))
    (hpass : ComputableInPolyTime onPass encMulNetCtx encHComMulHybridWordState)
    (hfail : ComputableInPolyTime onFail encMulNetCtx encHComMulHybridWordState) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (if cond x then
        match o1 x, o2 x, o3 x with
        | some a, some b, some c => loop x a b c >>= fun r => match r with
          | .waiting => pure (.ack, x.st)
          | .passed _ => pure (.ack, onPass x)
          | .failed => pure (.ack, onFail x)
        | _, _, _ => pure (.ack, x.st)
      else pure (.ack, x.st)) := by
  have hpost : ComputableInPolyTime (fun z : MulNetCtx × CheckLoopRes =>
      (MulNetR.ack,
        if checkResTag z.2 == 1 then onPass z.1
        else if checkResTag z.2 == 2 then onFail z.1
        else z.1.st)) (encProd encMulNetCtx encCheckLoopRes) encMulNetOut := by realize_ppt
  have hbody : IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (loop x ((o1 x).getD d1) ((o2 x).getD d2) ((o3 x).getD d3) >>= fun r =>
        pure (MulNetR.ack,
          if checkResTag r == 1 then onPass x
          else if checkResTag r == 2 then onFail x
          else x.st)) :=
    mulPartyIface.isOraclePPTOn_lowerWith_bind hloop
      (mulPartyIface.isOraclePPTOn_lowerWith_pure (lim := fun z => z.1.lim) hpost)
  refine (mulPartyIface.isOraclePPTOn_lowerWith_cond
    (by realize_ppt : ComputableInPolyTime
      (fun x => cond x && (o1 x).isSome && (o2 x).isSome && (o3 x).isSome) _ encBool)
    hbody ctx_ack).congr fun x _ _ _ => ?_
  cases cond x <;> cases o1 x <;> cases o2 x <;> cases o3 x <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  congr 3; funext r; cases r <;> rfl

private theorem oppt_queryAndPoll (party : Fin 2)
    (slot : MulNetCtx → ℕ) (slotFn : MulNetCtx → ℕ → ℕ) (k : MulNetCtx → ℕ)
    (hs : ComputableInPolyTime slot encMulNetCtx encNat)
    (hfn : ComputableInPolyTime (fun p : MulNetCtx × ℕ => slotFn p.1 p.2)
      (encProd encMulNetCtx encUnary) encNat)
    (hk : ComputableInPolyTime k encMulNetCtx encUnary) :
    IsOraclePPTOn encMulNetCtx encBool fun x => mulLow x.lim (do
      let o ← qHComAnd party (.queryCommit (slot x))
      let ok ← pollCommitsLoop party (slotFn x) (k x)
      pure (o == some (.committed (slot x)) && ok)) := by
  have hq := mulOppt_qHComAnd (ea := encMulNetCtx) (lim := MulNetCtx.lim)
    (x := fun x => .queryCommit (slot x)) (by realize_ppt) (.const party) (by realize_ppt)
  have hp := mulOppt_pollCommitsLoop party (ea := encProd encMulNetCtx encOptAndOut)
    (lim := fun z => z.1.lim) (slotFn := fun z => slotFn z.1) (by realize_ppt)
    (hfn.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _)))
    (hk.comp (.fst _ _))
  refine mulPartyIface.isOraclePPTOn_lowerWith_bind hq
    (mulPartyIface.isOraclePPTOn_lowerWith_bind hp
      (mulPartyIface.isOraclePPTOn_lowerWith_pure (eb := encBool)
        (f := fun z : (MulNetCtx × Option HComAndOutput) × Bool =>
          z.1.2 == some (.committed (slot z.1.1)) && z.2) ?_))
  have hs' := hs.comp ((ComputableInPolyTime.fst encMulNetCtx encOptAndOut).comp
    (ComputableInPolyTime.fst _ encBool))
  realize_ppt

private theorem oppt_abortWord (cond hasReq : MulNetCtx → Bool)
    (upd : MulNetCtx → HComMulHybridWordState)
    (hc : ComputableInPolyTime cond encMulNetCtx encBool)
    (hr : ComputableInPolyTime hasReq encMulNetCtx encBool)
    (hu : ComputableInPolyTime upd encMulNetCtx encHComMulHybridWordState) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (if cond x then
        if hasReq x then pure (.ack, upd x) else pure (.ack, x.st)
      else pure (.ack, x.st)) :=
  (mulPartyIface.isOraclePPTOn_lowerWith_cond
    (by realize_ppt : ComputableInPolyTime (fun x => cond x && hasReq x) _ encBool)
    (mulPartyIface.isOraclePPTOn_lowerWith_pure
      (by realize_ppt : ComputableInPolyTime (fun x => (MulNetR.ack, upd x)) _ _))
    ctx_ack).congr fun x _ _ _ => by cases cond x <;> cases hasReq x <;> rfl

/-! ### Party-`0` outer-network branch certificates -/

private theorem oppt_initR :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetInitRWord x.c x.κ x.mId x.st) := by
  have hsl : ComputableInPolyTime (fun z : MulNetCtx × Bool => slotR z.1.c z.1.κ z.1.mId)
      (encProd encMulNetCtx encBool) encNat :=
    computable_slotR (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (mulPartyIface.isOraclePPTOn_lowerWith_sampleBool eval_unifBool
      (mulPartyIface.isOraclePPTOn_lowerWith_bind
        (mulOppt_qHComAnd (by realize_ppt) (.const 0)
          (by realize_ppt : ComputableInPolyTime (fun z : MulNetCtx × Bool =>
            HComAndInput.commit (slotR z.1.c z.1.κ z.1.mId) z.2) _ encHComAndInput))
        (mulPartyIface.isOraclePPTOn_lowerWith_pure
          (ea := encProd (encProd encMulNetCtx encBool) encOptAndOut)
          (lim := fun w => w.1.1.lim)
          (by realize_ppt : ComputableInPolyTime
            (fun w : (MulNetCtx × Bool) × Option HComAndOutput =>
              (MulNetR.ack, { w.1.1.st with p0 := { w.1.1.st.p0 with
                rBit := (w.1.1.mId, w.1.2) :: w.1.1.st.p0.rBit } })) _ encMulNetOut))))
    ctx_ack

private theorem oppt_startOT0_body :
    IsOraclePPTOn (encProd (encProd (encProd encMulNetCtx (encProd encMulSpec encBool)) encBits)
        encBits) encMulNetOut fun z =>
      let x := z.1.1.1; let sp := z.1.1.2.1; let R := z.1.1.2.2
      let rM := z.1.2; let uM := z.2
      mulLow x.lim (do
        commitListLoop 0 (slotMaskR x.c x.κ x.mId x.j) rM (2 * mulCheckReps x.κ)
        commitListLoop 0 (slotMaskU x.c x.κ x.mId x.j) uM (mulOTLen x.κ)
        let _ ← qOT 0 ⟨sp, x.mId, x.j⟩ (.send ⟨uM, List.zipWith (· ^^ ·) uM (R :: rM)⟩)
        pure (.ack, { x.st with p0 := { x.st.p0 with
          otData := ((x.mId, x.j), (rM, uM)) :: x.st.p0.otData } })) := by
  let eP := encProd encMulNetCtx (encProd encMulSpec encBool)
  let eZ := encProd (encProd eP encBits) encBits
  let hx : ComputableInPolyTime
      (fun z : ((MulNetCtx × (MulSpec × Bool)) × List Bool) × List Bool => z.1.1.1)
      eZ encMulNetCtx :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hκ := ctx_κ.comp hx
  have hrM : ComputableInPolyTime
      (fun z : ((MulNetCtx × (MulSpec × Bool)) × List Bool) × List Bool => z.1.2)
      eZ encBits := by realize_ppt
  have huM : ComputableInPolyTime
      (fun z : ((MulNetCtx × (MulSpec × Bool)) × List Bool) × List Bool => z.2)
      eZ encBits := by realize_ppt
  have hRr := ComputableInPolyTime.bitsAppend
    ((ComputableInPolyTime.of_finite (fun b : Bool => [b])).comp
      (by realize_ppt : ComputableInPolyTime
        (fun z : ((MulNetCtx × (MulSpec × Bool)) × List Bool) × List Bool => z.1.1.2.2) eZ encBool))
    hrM
  have hm1 := ComputableInPolyTime.bitsZipWithInput (· ^^ ·) huM hRr
  let f1 := hx.comp (ComputableInPolyTime.fst eZ encUnary)
  have hl1 := mulOppt_commitListLoop 0 (ea := eZ) (lim := fun z => z.1.1.1.lim)
    (slotFn := fun z => slotMaskR z.1.1.1.c z.1.1.1.κ z.1.1.1.mId z.1.1.1.j) (by realize_ppt)
    (computable_slotMaskR (ctx_c.comp f1) (ctx_κ.comp f1) (ctx_mId.comp f1)
      (ctx_j.comp f1) (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)))
    hrM (ComputableInPolyTime.unary_mul' (.const 2) (computable_mulCheckReps_unary hκ))
  have hl2 := mulOppt_commitListLoop 0 (ea := eZ) (lim := fun z => z.1.1.1.lim)
    (slotFn := fun z => slotMaskU z.1.1.1.c z.1.1.1.κ z.1.1.1.mId z.1.1.1.j) (by realize_ppt)
    (computable_slotMaskU (ctx_c.comp f1) (ctx_κ.comp f1) (ctx_mId.comp f1)
      (ctx_j.comp f1) (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)))
    huM (computable_mulOTLen_unary hκ)
  have hsend : IsOraclePPTOn eZ encMulNetOut fun z =>
      mulLow z.1.1.1.lim (do
        let _ ← qOT 0 ⟨z.1.1.2.1, z.1.1.1.mId, z.1.1.1.j⟩
          (.send ⟨z.2, List.zipWith (· ^^ ·) z.2 (z.1.1.2.2 :: z.1.2)⟩)
        pure (.ack, { z.1.1.1.st with p0 := { z.1.1.1.st.p0 with
          otData := ((z.1.1.1.mId, z.1.1.1.j), (z.1.2, z.2)) :: z.1.1.1.st.p0.otData } })) :=
    mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qOT 0 (ea := eZ) (lim := fun z => z.1.1.1.lim) (by realize_ppt)
        (by realize_ppt) (by realize_ppt))
      (mulPartyIface.isOraclePPTOn_lowerWith_pure (ea := encProd eZ encOptOTOut)
        (lim := fun w => w.1.1.1.1.lim)
        (by realize_ppt : ComputableInPolyTime
          (fun w : (((MulNetCtx × (MulSpec × Bool)) × List Bool) × List Bool) ×
              Option (OTOutput (List Bool)) =>
            (MulNetR.ack, { w.1.1.1.1.st with p0 := { w.1.1.1.1.st.p0 with
              otData := ((w.1.1.1.1.mId, w.1.1.1.1.j), (w.1.1.2, w.1.2)) ::
                w.1.1.1.1.st.p0.otData } }))
          _ encMulNetOut))
  have hmid : IsOraclePPTOn eZ encMulNetOut fun z =>
      mulLow z.1.1.1.lim (do
        commitListLoop 0 (slotMaskU z.1.1.1.c z.1.1.1.κ z.1.1.1.mId z.1.1.1.j) z.2
          (mulOTLen z.1.1.1.κ)
        let _ ← qOT 0 ⟨z.1.1.2.1, z.1.1.1.mId, z.1.1.1.j⟩
          (.send ⟨z.2, List.zipWith (· ^^ ·) z.2 (z.1.1.2.2 :: z.1.2)⟩)
        pure (.ack, { z.1.1.1.st with p0 := { z.1.1.1.st.p0 with
          otData := ((z.1.1.1.mId, z.1.1.1.j), (z.1.2, z.2)) :: z.1.1.1.st.p0.otData } })) :=
    mulPartyIface.isOraclePPTOn_lowerWith_bind hl2 (hsend.preprocess (.fst eZ encUnit))
  exact mulPartyIface.isOraclePPTOn_lowerWith_bind hl1 (hmid.preprocess (.fst eZ encUnit))

private theorem oppt_startOT0 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetStartOT0Word x.c x.κ x.mId x.j x.st) := by
  let eP := encProd encMulNetCtx (encProd encMulSpec encBool)
  have h2K : ComputableInPolyTime (fun p : MulNetCtx × (MulSpec × Bool) => 2 * mulCheckReps p.1.κ)
      eP encUnary :=
    ComputableInPolyTime.unary_mul' (.const 2) (computable_mulCheckReps_unary (by realize_ppt))
  have hL : ComputableInPolyTime (fun z : (MulNetCtx × (MulSpec × Bool)) × List Bool =>
      mulOTLen z.1.1.κ) (encProd eP encBits) encUnary :=
    computable_mulOTLen_unary (by realize_ppt)
  dsimp only [mulNetStartOT0Word]
  option_match_to_elim
  refine mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ ctx_ack
  exact mulPartyIface.isOraclePPTOn_lowerWith_optionCases2 encMulSpec encBool
    (by realize_ppt) (by realize_ppt)
    (mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_sample_uniformBits (lim := fun p => p.1.lim) h2K)
      (mulPartyIface.isOraclePPTOn_lowerWith_bind
        (mulOppt_sample_uniformBits (lim := fun z => z.1.1.lim) hL) oppt_startOT0_body))
    ctx_ack

private theorem oppt_respondChal1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetRespondChal1Word x.c x.κ x.mId x.j x.es x.st) := by
  have hloop := mulOppt_openCheckPairLoop (ea := encMulNetCtx) (lim := MulNetCtx.lim)
    (linY := fun x => linY1 x.c x.κ x.mId x.j) (linA := fun x => linA1 x.c x.κ x.mId x.j)
    (es := MulNetCtx.es) (by realize_ppt)
    (ctx_linCheck computable_linY1_with) (ctx_linCheck computable_linA1_with)
    (by realize_ppt) ctx_K
  have hret : IsOraclePPTOn (encProd encMulNetCtx encUnit) encMulNetOut fun z =>
      mulLow z.1.lim (pure (MulNetR.ack, { z.1.st with p0 := { z.1.st.p0 with
        chal1Done := (z.1.mId, z.1.j) :: z.1.st.p0.chal1Done } })) :=
    mulPartyIface.isOraclePPTOn_lowerWith_pure (lim := fun z => z.1.lim) (by realize_ppt)
  have hbody : IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (do
        openCheckPairLoop (linY1 x.c x.κ x.mId x.j) (linA1 x.c x.κ x.mId x.j) x.es
          (mulCheckReps x.κ)
        pure (.ack, { x.st with p0 := { x.st.p0 with
          chal1Done := (x.mId, x.j) :: x.st.p0.chal1Done } })) :=
    mulPartyIface.isOraclePPTOn_lowerWith_bind hloop hret
  refine (mulPartyIface.isOraclePPTOn_lowerWith_cond
    (by realize_ppt : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p0.otData.lookup (x.mId, x.j)).isSome && !x.st.p0.chal1Done.contains (x.mId, x.j) &&
        (x.es.length == mulCheckReps x.κ) && !x.st.p0.aborted.contains x.mId) _ encBool)
    hbody ctx_ack).congr fun x _ _ _ => ?_
  by_cases hl : x.es.length = mulCheckReps x.κ
  · simp only [mulNetRespondChal1Word, hl, beq_self_eq_true, decide_true]
  · simp only [mulNetRespondChal1Word, hl, beq_false_of_ne hl, decide_false]

private def sendChal2Miss (x : MulNetCtx) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) := do
  let es ← ProbOracleComp.sample (uniformBits (mulCheckReps x.κ))
  openCheckPairLoop (linY2 x.c x.κ x.mId x.j) (linA2 x.c x.κ x.mId x.j) es (mulCheckReps x.κ)
  pure (.challenge (some es),
    { x.st with p0 := { x.st.p0 with chal2 := ((x.mId, x.j), es) :: x.st.p0.chal2 } })

private theorem oppt_sendChal2_poll :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (do
        let oc ← qHComAnd 0 (.queryCommit (slotChoiceC x.c x.κ x.mId x.j))
        let ov ← pollCommitsLoop 0 (slotRecvV x.c x.κ x.mId x.j) (mulOTLen x.κ)
        if oc == some (.committed (slotChoiceC x.c x.κ x.mId x.j)) && ov then do
          let es ← ProbOracleComp.sample (uniformBits (mulCheckReps x.κ))
          openCheckPairLoop (linY2 x.c x.κ x.mId x.j) (linA2 x.c x.κ x.mId x.j) es
            (mulCheckReps x.κ)
          pure (.challenge (some es),
            { x.st with p0 := { x.st.p0 with chal2 := ((x.mId, x.j), es) :: x.st.p0.chal2 } })
        else pure (.challenge none, x.st)) := by
  have hok := oppt_queryAndPoll 0 (fun x => slotChoiceC x.c x.κ x.mId x.j)
    (fun x => slotRecvV x.c x.κ x.mId x.j) (fun x => mulOTLen x.κ)
    (computable_slotChoiceC ctx_c ctx_κ ctx_mId ctx_j)
    (computable_slotRecvV (ctx_c.comp (.fst _ _)) (ctx_κ.comp (.fst _ _))
      (ctx_mId.comp (.fst _ _)) (ctx_j.comp (.fst _ _))
      (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)))
    (computable_mulOTLen_unary ctx_κ)
  have hsend : IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (sendChal2Miss x) := by
    dsimp only [sendChal2Miss]
    let eB := encProd encMulNetCtx encBits
    have hproj : ComputableInPolyTime
        (fun p : ((MulNetCtx × List Bool) × ℕ) × Bool => ((p.1.1.1, p.1.2), p.2))
        (encProd (encProd eB encUnary) encBool)
        (encProd (encProd encMulNetCtx encUnary) encBool) := by realize_ppt
    have hl := mulOppt_openCheckPairLoop (ea := eB) (lim := fun z => z.1.lim)
      (linY := fun z => linY2 z.1.c z.1.κ z.1.mId z.1.j)
      (linA := fun z => linA2 z.1.c z.1.κ z.1.mId z.1.j) (by realize_ppt)
      ((ctx_linCheck computable_linY2_with).comp hproj)
      ((ctx_linCheck computable_linA2_with).comp hproj)
      (ComputableInPolyTime.snd _ _) (ctx_K.comp (.fst _ _))
    exact mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_sample_uniformBits (lim := MulNetCtx.lim) ctx_K)
      (mulPartyIface.isOraclePPTOn_lowerWith_bind hl
        (mulPartyIface.isOraclePPTOn_lowerWith_pure (ea := encProd eB encUnit) (eb := encMulNetOut)
          (lim := fun w => w.1.1.lim)
          (f := fun w => (.challenge (some w.1.2),
            { w.1.1.st with p0 := { w.1.1.st.p0 with
              chal2 := ((w.1.1.mId, w.1.1.j), w.1.2) :: w.1.1.st.p0.chal2 } }))
          (by realize_ppt)))
  let fb := ComputableInPolyTime.fst encMulNetCtx encBool
  have hbranch : IsOraclePPTOn (encProd encMulNetCtx encBool) encMulNetOut fun z =>
      mulLow z.1.lim (if z.2 then sendChal2Miss z.1 else pure (.challenge none, z.1.st)) :=
    mulPartyIface.isOraclePPTOn_lowerWith_cond (.snd _ _)
      (hsend.preprocess fb) (ctx_chalNone.preprocess fb)
  have hbind := mulPartyIface.isOraclePPTOn_lowerWith_bind
    (k := fun x (b : Bool) => if b then sendChal2Miss x else pure (.challenge none, x.st))
    hok hbranch
  exact hbind.congr fun _ _ _ _ => by simp only [sendChal2Miss, bind_assoc, pure_bind]

private theorem oppt_sendChal2 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetSendChal2Word x.c x.κ x.mId x.j x.st) :=
  oppt_sendChal_cached _ (fun x => x.st.p0.chal2.lookup (x.mId, x.j))
    (fun x => if (x.st.p0.otData.lookup (x.mId, x.j)).isSome then _
      else pure (.challenge none, x.st))
    (by realize_ppt) (by realize_ppt)
    (mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) oppt_sendChal2_poll ctx_chalNone)

private theorem oppt_verifyChal2 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetVerifyChal2Word x.c x.κ x.mId x.j x.st) := by
  refine (oppt_checkLoop_opt3 false ([], []) []
    (fun x => decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
      (x.st.p0.sessOk.lookup (x.mId, x.j)).isNone && !x.st.p0.aborted.contains x.mId)
    (fun x => x.st.p0.rBit.lookup x.mId) (fun x => x.st.p0.otData.lookup (x.mId, x.j))
    (fun x => x.st.p0.chal2.lookup (x.mId, x.j))
    (fun x R p es => verifyB2Loop x.c x.κ x.mId x.j R p.1 p.2 es (mulCheckReps x.κ))
    (fun x => { x.st with p0 := { x.st.p0 with
      sessOk := ((x.mId, x.j), true) :: x.st.p0.sessOk } })
    (fun x => { x.st with p0 := { x.st.p0 with
      sessOk := ((x.mId, x.j), false) :: x.st.p0.sessOk
      aborted := x.mId :: x.st.p0.aborted } })
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (mulOppt_verifyB2Loop (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) ctx_K)
    (by realize_ppt) (by realize_ppt)).congr fun x _ _ _ => ?_
  dsimp only [mulNetVerifyChal2Word]
  cases x.st.p0.rBit.lookup x.mId <;> cases x.st.p0.otData.lookup (x.mId, x.j) <;>
    cases x.st.p0.chal2.lookup (x.mId, x.j) <;> rfl

private theorem oppt_openD :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetOpenDWord x.c x.κ x.mId x.st) := by
  have hall := computable_allNat_with (ea := encMulNetCtx) ctx_K
    (f := fun x j => x.st.p0.sessOk.lookup (x.mId, j) == some true) (by realize_ppt)
  dsimp only [mulNetOpenDWord]
  option_match_to_elim
  refine mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases2 encMulSpec encBool
    (by realize_ppt) (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases encBool
    (by realize_ppt) ?_ (oppt_ack (by realize_ppt))
  let eP := encProd (encProd encMulNetCtx (encProd encMulSpec encBool)) encBool
  have hlin : ComputableInPolyTime (fun z : (MulNetCtx × (MulSpec × Bool)) × Bool =>
      linD z.1.1.c z.1.1.κ z.1.1.mId z.1.2.1.idA) eP encSlotList :=
    computable_linD (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact mulPartyIface.isOraclePPTOn_lowerWith_bind
    (mulOppt_qHComAnd (ea := eP) (lim := fun z => z.1.1.lim) (by realize_ppt) (.const 0)
      (by realize_ppt : ComputableInPolyTime (fun z : (MulNetCtx × (MulSpec × Bool)) × Bool =>
        HComAndInput.openLin (linD z.1.1.c z.1.1.κ z.1.1.mId z.1.2.1.idA))
        eP encHComAndInput))
    (mulPartyIface.isOraclePPTOn_lowerWith_pure (ea := encProd eP encOptAndOut)
      (lim := fun w => w.1.1.1.lim) (by realize_ppt))

private theorem oppt_commitU :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetCommitUWord x.c x.κ x.mId x.st) := by
  let eP := encProd (encProd encMulNetCtx encMulSpec) (encProd encBool encBool)
  let uOf (x : MulNetCtx) (R d e : Bool) : Bool :=
    (p0XorUWord x.st.p0 x.mId (mulCheckReps x.κ) ^^ (e && R)) ^^ (d && e)
  have hlinE : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec) × (Bool × Bool) =>
      linE z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idB) eP encSlotList :=
    computable_linE (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hlinCU : ComputableInPolyTime
      (fun z : ((MulNetCtx × MulSpec) × (Bool × Bool)) × Bool =>
        linCheckU z.1.1.1.c z.1.1.1.κ z.1.1.1.mId z.1.1.2.idU z.2)
      (encProd eP encBool) encSlotList :=
    computable_linCheckU (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (.snd _ _)
  have hxu : ComputableInPolyTime (fun p : ((MulNetCtx × MulSpec) × (Bool × Bool)) × Bool =>
      p0XorUWord p.1.1.1.st.p0 p.1.1.1.mId (mulCheckReps p.1.1.1.κ))
      (encProd eP encBool) encBool :=
    ctx_xorU.comp (by realize_ppt)
  have hu : ComputableInPolyTime (fun p : ((MulNetCtx × MulSpec) × (Bool × Bool)) × Bool =>
      uOf p.1.1.1 p.1.2.1 p.1.2.2 p.2) (encProd eP encBool) encBool := by realize_ppt [uOf]
  have hok : ComputableInPolyTime (fun p : ((MulNetCtx × MulSpec) × (Bool × Bool)) × Bool =>
      let z := p.1
      let e := p.2
      let u := uOf z.1.1 z.2.1 z.2.2 e
      { z.1.1.st with p0 := { z.1.1.st.p0 with
        bits := (z.1.2.idU, u) :: z.1.1.st.p0.bits
        beaverU := (z.1.1.mId, u) :: z.1.1.st.p0.beaverU } })
      (encProd eP encBool) encHComMulHybridWordState := by realize_ppt
  dsimp only [mulNetCommitUWord]
  option_match_to_elim
  refine mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases encMulSpec (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases2 encBool encBool
    (by realize_ppt) (by realize_ppt) ?_ (oppt_ack (by realize_ppt))
  exact oppt_beaver_commit_guard (ea := eP) 0 (fun z => z.1.1.lim) (fun z => z.1.1.st)
    (fun z => (z.1.1.st.p0.bits.lookup z.1.2.idU).elim true fun _ => false)
    (fun z => linE z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idB) (fun z => z.1.2.idU)
    (fun z e => uOf z.1.1 z.2.1 z.2.2 e)
    (fun z e => linCheckU z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idU e)
    (fun z e => { z.1.1.st with p0 := { z.1.1.st.p0 with
      bits := (z.1.2.idU, uOf z.1.1 z.2.1 z.2.2 e) :: z.1.1.st.p0.bits
      beaverU := (z.1.1.mId, uOf z.1.1 z.2.1 z.2.2 e) :: z.1.1.st.p0.beaverU } })
    (fun z => { z.1.1.st with p0 := { z.1.1.st.p0 with
      aborted := z.1.1.mId :: z.1.1.st.p0.aborted } })
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hlinE (by realize_ppt)
    hu hlinCU hok (by realize_ppt)

private theorem oppt_finish0 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetFinish0Word x.c x.κ x.mId x.st) := by
  let eP := encProd (encProd encMulNetCtx encMulSpec) (encProd encBool encBool)
  have hlin : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec) × (Bool × Bool) =>
      linCheckV z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idV z.2.1) eP encSlotList :=
    computable_linCheckV (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt)
  have hpost : ComputableInPolyTime (fun w : ((MulNetCtx × MulSpec) × Bool × Bool) ×
        Option HComAndOutput =>
      (MulNetR.ack,
        if (andOutOpenedBit w.2).isSome then
          if (andOutOpenedBit w.2).getD false then
            { w.1.1.1.st with p0 := { w.1.1.1.st.p0 with
              aborted := w.1.1.1.mId :: w.1.1.1.st.p0.aborted } }
          else
            { w.1.1.1.st with p0 := { w.1.1.1.st.p0 with
              outShare := (w.1.1.1.mId, w.1.2.2) :: w.1.1.1.st.p0.outShare } }
        else if andOutIsAborted w.2 then
          { w.1.1.1.st with p0 := { w.1.1.1.st.p0 with
            aborted := w.1.1.1.mId :: w.1.1.1.st.p0.aborted } }
        else w.1.1.1.st)) (encProd eP encOptAndOut) encMulNetOut := by realize_ppt
  have hbody : IsOraclePPTOn eP encMulNetOut fun z =>
      mulLow z.1.1.lim (do
        let ov ← qHComAnd 0 (.queryOpen (linCheckV z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idV z.2.1))
        pure (MulNetR.ack,
          if (andOutOpenedBit ov).isSome then
            if (andOutOpenedBit ov).getD false then
              { z.1.1.st with p0 := { z.1.1.st.p0 with
                aborted := z.1.1.mId :: z.1.1.st.p0.aborted } }
            else
              { z.1.1.st with p0 := { z.1.1.st.p0 with
                outShare := (z.1.1.mId, z.2.2) :: z.1.1.st.p0.outShare } }
          else if andOutIsAborted ov then
            { z.1.1.st with p0 := { z.1.1.st.p0 with
              aborted := z.1.1.mId :: z.1.1.st.p0.aborted } }
          else z.1.1.st)) :=
    mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qHComAnd (ea := eP) (lim := fun z => z.1.1.lim) (by realize_ppt) (.const 0)
        (by realize_ppt : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec) × Bool × Bool =>
          HComAndInput.queryOpen (linCheckV z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idV z.2.1))
          eP encHComAndInput))
      (mulPartyIface.isOraclePPTOn_lowerWith_pure (lim := fun w => w.1.1.1.lim) hpost)
  dsimp only [mulNetFinish0Word]
  option_match_to_elim
  refine mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases encMulSpec (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases2 encBool encBool
    (by realize_ppt) (by realize_ppt) ?_ (oppt_ack (by realize_ppt))
  refine hbody.congr fun z _ _ _ => ?_
  congr 3; funext ov
  rcases ov with _ | (_ | ⟨_, _ | _⟩ | _ | _) <;> rfl

/-! ### Party-`1` outer-network branch certificates -/

private theorem oppt_startOT1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetStartOT1Word x.c x.κ x.mId x.j x.st) := by
  dsimp only [mulNetStartOT1Word]
  option_match_to_elim
  refine mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases encMulSpec (by realize_ppt) ?_ ctx_ack
  exact mulPartyIface.isOraclePPTOn_lowerWith_sampleBool eval_unifBool
    (mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qOT 1 (by realize_ppt)
        (by realize_ppt : ComputableInPolyTime (fun w : (MulNetCtx × MulSpec) × Bool =>
          (⟨w.1.2, w.1.1.mId, w.1.1.j⟩ : MulOTSID)) _ encMulOTSID)
        (by realize_ppt : ComputableInPolyTime (fun w : (MulNetCtx × MulSpec) × Bool =>
          OTInput.choose w.2) _ encOTBitsInput))
      (mulPartyIface.isOraclePPTOn_lowerWith_pure
        (ea := encProd (encProd (encProd encMulNetCtx encMulSpec) encBool) encOptOTOut)
        (lim := fun u => u.1.1.1.lim)
        (by realize_ppt : ComputableInPolyTime
          (fun u : ((MulNetCtx × MulSpec) × Bool) × Option (OTOutput (List Bool)) =>
            (MulNetR.ack, { u.1.1.1.st with p1 := { u.1.1.1.st.p1 with
              choice := ((u.1.1.1.mId, u.1.1.1.j), u.1.2) :: u.1.1.1.st.p1.choice } }))
          _ encMulNetOut)))

private theorem oppt_commitOT1_cont :
    IsOraclePPTOn (encProd (encProd encMulNetCtx (encProd encMulSpec encBool)) encOptOTOut)
        encMulNetOut fun z =>
      mulLow z.1.1.lim (match z.2 with
        | some (.delivered vs) =>
          if vs.length = mulOTLen z.1.1.κ then do
            let _ ← qHComAnd 1 (.commit (slotChoiceC z.1.1.c z.1.1.κ z.1.1.mId z.1.1.j) z.1.2.2)
            commitListLoop 1 (slotRecvV z.1.1.c z.1.1.κ z.1.1.mId z.1.1.j) vs (mulOTLen z.1.1.κ)
            pure (.ack, { z.1.1.st with p1 := { z.1.1.st.p1 with
              recvV := ((z.1.1.mId, z.1.1.j), vs) :: z.1.1.st.p1.recvV } })
          else pure (.ack, z.1.1.st)
        | some .aborted =>
          pure (.ack, { z.1.1.st with p1 := { z.1.1.st.p1 with
            aborted := z.1.1.mId :: z.1.1.st.p1.aborted } })
        | none => pure (.ack, z.1.1.st)) := by
  let eP := encProd encMulNetCtx (encProd encMulSpec encBool)
  let eZ := encProd eP encOptOTOut
  have hvs : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec × Bool) ×
        Option (OTOutput (List Bool)) => (otOutDelivered z.2).getD []) eZ encBits := by realize_ppt
  have hL : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec × Bool) ×
        Option (OTOutput (List Bool)) => mulOTLen z.1.1.κ) eZ encUnary :=
    computable_mulOTLen_unary (by realize_ppt)
  have hlenEq := ComputableInPolyTime.beq (ComputableInPolyTime.length_bits_comp hvs) hL
  have hslC : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec × Bool) ×
        Option (OTOutput (List Bool)) => slotChoiceC z.1.1.c z.1.1.κ z.1.1.mId z.1.1.j)
      eZ encNat :=
    computable_slotChoiceC (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hret : IsOraclePPTOn (encProd (encProd eZ encOptAndOut) encUnit) encMulNetOut fun w =>
      mulLow w.1.1.1.1.lim (pure (MulNetR.ack, { w.1.1.1.1.st with p1 := { w.1.1.1.1.st.p1 with
        recvV := ((w.1.1.1.1.mId, w.1.1.1.1.j), (otOutDelivered w.1.1.2).getD []) ::
          w.1.1.1.1.st.p1.recvV } })) :=
    mulPartyIface.isOraclePPTOn_lowerWith_pure (lim := fun w => w.1.1.1.1.lim) (by realize_ppt)
  have hloop := mulOppt_commitListLoop 1 (ea := encProd eZ encOptAndOut)
    (lim := fun w => w.1.1.1.lim)
    (slotFn := fun w => slotRecvV w.1.1.1.c w.1.1.1.κ w.1.1.1.mId w.1.1.1.j) (by realize_ppt)
    (computable_slotRecvV (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)))
    (hvs.comp (.fst _ _)) (hL.comp (.fst _ _))
  have hdel : IsOraclePPTOn eZ encMulNetOut fun z =>
      mulLow z.1.1.lim (do
        let _ ← qHComAnd 1 (.commit (slotChoiceC z.1.1.c z.1.1.κ z.1.1.mId z.1.1.j) z.1.2.2)
        commitListLoop 1 (slotRecvV z.1.1.c z.1.1.κ z.1.1.mId z.1.1.j)
          ((otOutDelivered z.2).getD []) (mulOTLen z.1.1.κ)
        pure (MulNetR.ack, { z.1.1.st with p1 := { z.1.1.st.p1 with
          recvV := ((z.1.1.mId, z.1.1.j), (otOutDelivered z.2).getD []) ::
            z.1.1.st.p1.recvV } })) :=
    mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qHComAnd (ea := eZ) (lim := fun z => z.1.1.lim) (by realize_ppt) (.const 1)
        (by realize_ppt : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec × Bool) ×
            Option (OTOutput (List Bool)) =>
          HComAndInput.commit (slotChoiceC z.1.1.c z.1.1.κ z.1.1.mId z.1.1.j) z.1.2.2)
          eZ encHComAndInput))
      (mulPartyIface.isOraclePPTOn_lowerWith_bind hloop hret)
  have helse := mulPartyIface.isOraclePPTOn_lowerWith_pure (ea := eZ) (eb := encMulNetOut)
    (lim := fun z => z.1.1.lim)
    (f := fun z => (MulNetR.ack,
      if otOutIsAborted z.2 then
        { z.1.1.st with p1 := { z.1.1.st.p1 with aborted := z.1.1.mId :: z.1.1.st.p1.aborted } }
      else z.1.1.st)) (by realize_ppt)
  refine (mulPartyIface.isOraclePPTOn_lowerWith_cond
    (c := fun z : (MulNetCtx × MulSpec × Bool) × Option (OTOutput (List Bool)) =>
      (otOutDelivered z.2).isSome && (((otOutDelivered z.2).getD []).length == mulOTLen z.1.1.κ))
    (by realize_ppt) hdel helse).congr fun z _ _ _ => ?_
  rcases z.2 with _ | (vs | _) <;> simp [otOutDelivered, otOutIsAborted]

private theorem oppt_commitOT1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetCommitOT1Word x.c x.κ x.mId x.j x.st) := by
  let eP := encProd encMulNetCtx (encProd encMulSpec encBool)
  dsimp only [mulNetCommitOT1Word]
  option_match_to_elim
  refine mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases2 encMulSpec encBool
    (by realize_ppt) (by realize_ppt) ?_ ctx_ack
  exact mulPartyIface.isOraclePPTOn_lowerWith_bind
    (mulOppt_qOT 1 (ea := eP) (lim := fun p => p.1.lim) (by realize_ppt)
      (by realize_ppt : ComputableInPolyTime (fun p : MulNetCtx × MulSpec × Bool =>
        (⟨p.2.1, p.1.mId, p.1.j⟩ : MulOTSID)) eP encMulOTSID)
      (ComputableInPolyTime.const (encOut := encOTBitsInput) .query))
    oppt_commitOT1_cont

private def check0Post (x : MulNetCtx) (ok1 : Bool) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) := do
  let okU ← pollCommitsLoop 1 (slotMaskU x.c x.κ x.mId x.j) (mulOTLen x.κ)
  pure (MulNetR.ack,
    if ok1 && okU then
      { x.st with p1 := { x.st.p1 with ready0 := (x.mId, x.j) :: x.st.p1.ready0 } }
    else x.st)

private theorem oppt_check0Com :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetCheck0ComWord x.c x.κ x.mId x.j x.st) := by
  have hok1 := oppt_queryAndPoll 1 (fun x => slotR x.c x.κ x.mId)
    (fun x => slotMaskR x.c x.κ x.mId x.j) (fun x => 2 * mulCheckReps x.κ)
    (computable_slotR ctx_c ctx_κ ctx_mId)
    (computable_slotMaskR (ctx_c.comp (.fst _ _)) (ctx_κ.comp (.fst _ _))
      (ctx_mId.comp (.fst _ _)) (ctx_j.comp (.fst _ _))
      (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)))
    (ComputableInPolyTime.unary_mul' (.const 2) ctx_K)
  let fb := (ComputableInPolyTime.fst encMulNetCtx encBool).comp (.fst _ encUnary)
  have hpU := mulOppt_pollCommitsLoop 1 (ea := encProd encMulNetCtx encBool)
    (lim := fun z => z.1.lim) (slotFn := fun z => slotMaskU z.1.c z.1.κ z.1.mId z.1.j)
    (by realize_ppt)
    (computable_slotMaskU (ctx_c.comp fb) (ctx_κ.comp fb) (ctx_mId.comp fb)
      (ctx_j.comp fb) (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)))
    (computable_mulOTLen_unary (ctx_κ.comp (.fst _ _)))
  have hpost : ComputableInPolyTime (fun z : (MulNetCtx × Bool) × Bool =>
      (MulNetR.ack,
        if z.1.2 && z.2 then
          { z.1.1.st with p1 := { z.1.1.st.p1 with
            ready0 := (z.1.1.mId, z.1.1.j) :: z.1.1.st.p1.ready0 } }
        else z.1.1.st)) (encProd (encProd encMulNetCtx encBool) encBool) encMulNetOut := by
    realize_ppt
  have hstep1 : IsOraclePPTOn (encProd encMulNetCtx encBool) encMulNetOut fun z =>
      mulLow z.1.lim (check0Post z.1 z.2) := by
    dsimp only [check0Post]
    exact mulPartyIface.isOraclePPTOn_lowerWith_bind hpU
      (mulPartyIface.isOraclePPTOn_lowerWith_pure (lim := fun z => z.1.1.lim) hpost)
  have hbody := mulPartyIface.isOraclePPTOn_lowerWith_bind (k := check0Post) hok1 hstep1
  refine (mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt : ComputableInPolyTime
      (fun x : MulNetCtx => decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p1.recvV.lookup (x.mId, x.j)).isSome && !x.st.p1.ready0.contains (x.mId, x.j) &&
        !x.st.p1.aborted.contains x.mId) _ encBool)
    hbody ctx_ack).congr fun x _ _ _ => ?_
  dsimp only [mulNetCheck0ComWord]
  split_ifs <;> try rfl
  simp only [check0Post, bind_assoc, pure_bind]
  congr 3
  funext _
  congr 1
  funext _
  congr 1
  funext _
  split_ifs <;> rfl

private theorem oppt_sendChal1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetSendChal1Word x.c x.κ x.mId x.j x.st) := by
  have hall := computable_allNat_with (ea := encMulNetCtx) ctx_K
    (f := fun x j' => x.st.p1.ready0.contains (x.mId, j')) (by realize_ppt)
  have hsamp : IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (do
        let es ← ProbOracleComp.sample (uniformBits (mulCheckReps x.κ))
        pure (.challenge (some es),
          { x.st with p1 := { x.st.p1 with
            chal1 := ((x.mId, x.j), es) :: x.st.p1.chal1 } })) :=
    mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_sample_uniformBits (lim := MulNetCtx.lim) ctx_K)
      (mulPartyIface.isOraclePPTOn_lowerWith_pure (lim := fun z => z.1.lim)
        (by realize_ppt : ComputableInPolyTime (fun z : MulNetCtx × List Bool =>
          (MulNetR.challenge (some z.2),
            { z.1.st with p1 := { z.1.st.p1 with
              chal1 := ((z.1.mId, z.1.j), z.2) :: z.1.st.p1.chal1 } })) _ encMulNetOut))
  exact oppt_sendChal_cached _ (fun x => x.st.p1.chal1.lookup (x.mId, x.j))
    (fun x => if allNat (fun j' => x.st.p1.ready0.contains (x.mId, j')) (mulCheckReps x.κ) then _
      else pure (.challenge none, x.st))
    (by realize_ppt) (by realize_ppt)
    (mulPartyIface.isOraclePPTOn_lowerWith_cond hall hsamp ctx_chalNone)

private theorem oppt_verifyChal1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetVerifyChal1Word x.c x.κ x.mId x.j x.st) := by
  refine (oppt_checkLoop_opt3 false [] []
    (fun x => decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
      (x.st.p1.check1Ok.lookup (x.mId, x.j)).isNone && !x.st.p1.aborted.contains x.mId)
    (fun x => x.st.p1.choice.lookup (x.mId, x.j)) (fun x => x.st.p1.recvV.lookup (x.mId, x.j))
    (fun x => x.st.p1.chal1.lookup (x.mId, x.j))
    (fun x ch vs es => checkRecvLoop (linY1 x.c x.κ x.mId x.j) (linA1 x.c x.κ x.mId x.j)
      0 es vs ch (mulCheckReps x.κ))
    (fun x => { x.st with p1 := { x.st.p1 with
      check1Ok := ((x.mId, x.j), true) :: x.st.p1.check1Ok } })
    (fun x => { x.st with p1 := { x.st.p1 with
      check1Ok := ((x.mId, x.j), false) :: x.st.p1.check1Ok
      aborted := x.mId :: x.st.p1.aborted } })
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (mulOppt_checkRecvLoop (by realize_ppt) (ctx_linCheck computable_linY1_with)
      (ctx_linCheck computable_linA1_with) (.const 0) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) ctx_K)
    (by realize_ppt) (by realize_ppt)).congr fun x _ _ _ => ?_
  dsimp only [mulNetVerifyChal1Word]
  cases x.st.p1.choice.lookup (x.mId, x.j) <;> cases x.st.p1.recvV.lookup (x.mId, x.j) <;>
    cases x.st.p1.chal1.lookup (x.mId, x.j) <;> rfl

private theorem oppt_respondChal2_cont :
    IsOraclePPTOn (encProd (encProd encMulNetCtx (encProd encBool encBits)) encCheckLoopRes)
        encMulNetOut fun z =>
      mulLow z.1.1.lim (match z.2 with
        | .waiting => pure (.ack, z.1.1.st)
        | .passed ys => do
          openB2Loop z.1.1.c z.1.1.κ z.1.1.mId z.1.1.j z.1.1.es ys (mulCheckReps z.1.1.κ)
          pure (.ack, { z.1.1.st with p1 := { z.1.1.st.p1 with
            check2Ok := ((z.1.1.mId, z.1.1.j), true) :: z.1.1.st.p1.check2Ok } })
        | .failed =>
          pure (.ack, { z.1.1.st with p1 := { z.1.1.st.p1 with
            check2Ok := ((z.1.1.mId, z.1.1.j), false) :: z.1.1.st.p1.check2Ok
            aborted := z.1.1.mId :: z.1.1.st.p1.aborted } })) := by
  let eZ := encProd (encProd encMulNetCtx (encProd encBool encBits)) encCheckLoopRes
  have hopen : IsOraclePPTOn eZ encMulNetOut fun z =>
      mulLow z.1.1.lim (do
        openB2Loop z.1.1.c z.1.1.κ z.1.1.mId z.1.1.j z.1.1.es (checkResYs z.2)
          (mulCheckReps z.1.1.κ)
        pure (.ack, { z.1.1.st with p1 := { z.1.1.st.p1 with
          check2Ok := ((z.1.1.mId, z.1.1.j), true) :: z.1.1.st.p1.check2Ok } })) :=
    mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_openB2Loop (ea := eZ) (lim := fun z => z.1.1.lim) (c := fun z => z.1.1.c)
        (κ := fun z => z.1.1.κ) (mId := fun z => z.1.1.mId) (j := fun z => z.1.1.j)
        (es := fun z => z.1.1.es) (ys := fun z => checkResYs z.2)
        (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt)
        (ctx_K.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))
      (mulPartyIface.isOraclePPTOn_lowerWith_pure (ea := encProd eZ encUnit) (eb := encMulNetOut)
        (lim := fun w => w.1.1.1.lim)
        (by realize_ppt : ComputableInPolyTime
          (fun w : ((MulNetCtx × Bool × List Bool) × CheckLoopRes) × Unit =>
            (MulNetR.ack, { w.1.1.1.st with p1 := { w.1.1.1.st.p1 with
              check2Ok := ((w.1.1.1.mId, w.1.1.1.j), true) :: w.1.1.1.st.p1.check2Ok } }))
          _ encMulNetOut))
  have helse := mulPartyIface.isOraclePPTOn_lowerWith_pure (ea := eZ) (eb := encMulNetOut)
    (lim := fun z => z.1.1.lim)
    (f := fun z => (MulNetR.ack,
      if checkResTag z.2 == 2 then
        { z.1.1.st with p1 := { z.1.1.st.p1 with
          check2Ok := ((z.1.1.mId, z.1.1.j), false) :: z.1.1.st.p1.check2Ok
          aborted := z.1.1.mId :: z.1.1.st.p1.aborted } }
      else z.1.1.st)) (by realize_ppt)
  refine (mulPartyIface.isOraclePPTOn_lowerWith_cond
    (c := fun z : (MulNetCtx × Bool × List Bool) × CheckLoopRes => checkResTag z.2 == 1)
    (by realize_ppt) hopen helse).congr fun z _ _ _ => ?_
  cases z.2 <;> rfl

private theorem oppt_respondChal2 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetRespondChal2Word x.c x.κ x.mId x.j x.es x.st) := by
  let eP := encProd encMulNetCtx (encProd encBool encBits)
  have hproj : ComputableInPolyTime (fun p : ((MulNetCtx × (Bool × List Bool)) × ℕ) × Bool =>
      ((p.1.1.1, p.1.2), p.2))
      (encProd (encProd eP encUnary) encBool)
      (encProd (encProd encMulNetCtx encUnary) encBool) := by
    realize_ppt
  have hloop := mulOppt_checkRecvLoop (ea := eP) (lim := fun p => p.1.lim)
    (linY := fun p => linY2 p.1.c p.1.κ p.1.mId p.1.j)
    (linA := fun p => linA2 p.1.c p.1.κ p.1.mId p.1.j)
    (vShift := fun p => mulCheckReps p.1.κ) (es := fun p => p.1.es)
    (vs := fun p => p.2.2) (ch := fun p => p.2.1) (by realize_ppt)
    ((ctx_linCheck computable_linY2_with).comp hproj)
    ((ctx_linCheck computable_linA2_with).comp hproj)
    (computable_mulCheckReps_unary (by realize_ppt)) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (ctx_K.comp (.fst _ _))
  have hc : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p1.check1Ok.lookup (x.mId, x.j) == some true) &&
        (x.st.p1.check2Ok.lookup (x.mId, x.j)).elim true (fun _ => false) &&
        decide (x.es.length = mulCheckReps x.κ) && !x.st.p1.aborted.contains x.mId)
      encMulNetCtx encBool := by
    refine (by realize_ppt : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p1.check1Ok.lookup (x.mId, x.j) == some true) &&
        (x.st.p1.check2Ok.lookup (x.mId, x.j)).isNone &&
        (x.es.length == mulCheckReps x.κ) && !x.st.p1.aborted.contains x.mId)
      encMulNetCtx encBool).of_enc_eq fun x => congrArg encBool ?_
    cases x.st.p1.check2Ok.lookup (x.mId, x.j) <;>
      by_cases hl : x.es.length = mulCheckReps x.κ <;> simp [hl]
  dsimp only [mulNetRespondChal2Word]
  option_match_to_elim
  refine mulPartyIface.isOraclePPTOn_lowerWith_cond hc ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases2 encBool encBits
    (by realize_ppt) (by realize_ppt) ?_ ctx_ack
  exact mulPartyIface.isOraclePPTOn_lowerWith_bind hloop oppt_respondChal2_cont

private theorem oppt_openE :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetOpenEWord x.c x.κ x.mId x.st) := by
  have hall := computable_allNat_with (ea := encMulNetCtx) ctx_K
    (f := fun x j => x.st.p1.check2Ok.lookup (x.mId, j) == some true) (by realize_ppt)
  dsimp only [mulNetOpenEWord]
  option_match_to_elim
  refine mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases encMulSpec (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases encBool
    (by realize_ppt) ?_ (oppt_ack (by realize_ppt))
  let eP := encProd (encProd encMulNetCtx encMulSpec) encBool
  have hlin : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec) × Bool =>
      linE z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idB) eP encSlotList :=
    computable_linE (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hxc : ComputableInPolyTime
      (fun w : ((MulNetCtx × MulSpec) × Bool) × Option HComAndOutput =>
        p1XorCWord w.1.1.1.st.p1 w.1.1.1.mId (mulCheckReps w.1.1.1.κ))
      (encProd eP encOptAndOut) encBool :=
    ctx_xorC.comp (by realize_ppt)
  exact mulPartyIface.isOraclePPTOn_lowerWith_bind
    (mulOppt_qHComAnd (ea := eP) (lim := fun z => z.1.1.lim) (by realize_ppt) (.const 1)
      (by realize_ppt : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec) × Bool =>
        HComAndInput.openLin (linE z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idB))
        eP encHComAndInput))
    (mulPartyIface.isOraclePPTOn_lowerWith_pure (ea := encProd eP encOptAndOut)
      (lim := fun w => w.1.1.1.lim) (by realize_ppt))

private theorem oppt_commitV :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetCommitVWord x.c x.κ x.mId x.st) := by
  let eP := encProd encMulNetCtx (encProd encMulSpec encBool)
  let vOf (x : MulNetCtx) (d : Bool) : Bool :=
    p1XorVWord x.st.p1 x.mId (mulCheckReps x.κ) ^^
      (d && p1XorCWord x.st.p1 x.mId (mulCheckReps x.κ))
  have hlinD : ComputableInPolyTime (fun z : MulNetCtx × (MulSpec × Bool) =>
      linD z.1.c z.1.κ z.1.mId z.2.1.idA) eP encSlotList :=
    computable_linD (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hlinCV : ComputableInPolyTime (fun z : (MulNetCtx × (MulSpec × Bool)) × Bool =>
      linCheckV z.1.1.c z.1.1.κ z.1.1.mId z.1.2.1.idV z.2) (encProd eP encBool) encSlotList :=
    computable_linCheckV (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (.snd _ _)
  have hxv : ComputableInPolyTime (fun p : (MulNetCtx × (MulSpec × Bool)) × Bool =>
      p1XorVWord p.1.1.st.p1 p.1.1.mId (mulCheckReps p.1.1.κ)) (encProd eP encBool) encBool :=
    ctx_xorV.comp (by realize_ppt)
  have hxc : ComputableInPolyTime (fun p : (MulNetCtx × (MulSpec × Bool)) × Bool =>
      p1XorCWord p.1.1.st.p1 p.1.1.mId (mulCheckReps p.1.1.κ)) (encProd eP encBool) encBool :=
    ctx_xorC.comp (by realize_ppt)
  have hv : ComputableInPolyTime (fun p : (MulNetCtx × (MulSpec × Bool)) × Bool =>
      vOf p.1.1 p.2) (encProd eP encBool) encBool := by realize_ppt [vOf]
  have hok : ComputableInPolyTime (fun p : (MulNetCtx × (MulSpec × Bool)) × Bool =>
      let z := p.1; let d := p.2; let v := vOf z.1 d
      { z.1.st with p1 := { z.1.st.p1 with
        bits := (z.2.1.idV, v) :: z.1.st.p1.bits
        beaverV := (z.1.mId, v) :: z.1.st.p1.beaverV } })
      (encProd eP encBool) encHComMulHybridWordState := by realize_ppt
  dsimp only [mulNetCommitVWord]
  option_match_to_elim
  refine mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases2 encMulSpec encBool
    (by realize_ppt) (by realize_ppt) ?_ ctx_ack
  exact oppt_beaver_commit_guard (ea := eP) 1 (fun z => z.1.lim) (fun z => z.1.st)
    (fun z => (z.1.st.p1.bits.lookup z.2.1.idV).elim true fun _ => false)
    (fun z => linD z.1.c z.1.κ z.1.mId z.2.1.idA) (fun z => z.2.1.idV)
    (fun z d => vOf z.1 d) (fun z d => linCheckV z.1.c z.1.κ z.1.mId z.2.1.idV d)
    (fun z d => { z.1.st with p1 := { z.1.st.p1 with
      bits := (z.2.1.idV, vOf z.1 d) :: z.1.st.p1.bits
      beaverV := (z.1.mId, vOf z.1 d) :: z.1.st.p1.beaverV } })
    (fun z => { z.1.st with p1 := { z.1.st.p1 with aborted := z.1.mId :: z.1.st.p1.aborted } })
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hlinD (by realize_ppt)
    hv hlinCV hok (by realize_ppt)

private def finish1Post (x : MulNetCtx) (e v : Bool)
    (od ou : Option HComAndOutput) : MulNetR × HComMulHybridWordState :=
  (MulNetR.ack,
    if (andOutOpenedBit od).isSome && (andOutOpenedBit ou).isSome then
      if (andOutOpenedBit ou).getD false == ((andOutOpenedBit od).getD false && e) then
        { x.st with p1 := { x.st.p1 with outShare := (x.mId, v) :: x.st.p1.outShare } }
      else { x.st with p1 := { x.st.p1 with aborted := x.mId :: x.st.p1.aborted } }
    else if andOutIsAborted od || andOutIsAborted ou then
      { x.st with p1 := { x.st.p1 with aborted := x.mId :: x.st.p1.aborted } }
    else x.st)

private theorem finish1_reply_eq (x : MulNetCtx) (e v : Bool)
    (od ou : Option HComAndOutput) :
    (pure (finish1Post x e v od ou) :
        ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState)) =
      match od, ou with
      | some (.openedLin _ d), some (.openedLin _ w) =>
        if w == (d && e) then
          pure (.ack, { x.st with p1 := { x.st.p1 with
            outShare := (x.mId, v) :: x.st.p1.outShare } })
        else
          pure (.ack, { x.st with p1 := { x.st.p1 with aborted := x.mId :: x.st.p1.aborted } })
      | some .aborted, _ | _, some .aborted =>
        pure (.ack, { x.st with p1 := { x.st.p1 with aborted := x.mId :: x.st.p1.aborted } })
      | _, _ => pure (.ack, x.st) := by
  dsimp only [finish1Post]
  rcases od with _ | (_ | ⟨_, d⟩ | _ | _) <;> rcases ou with _ | (_ | ⟨_, w⟩ | _ | _) <;>
    try rfl
  cases d <;> cases w <;> cases e <;> rfl

private theorem oppt_finish1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetFinish1Word x.c x.κ x.mId x.st) := by
  let eP := encProd (encProd encMulNetCtx encMulSpec) (encProd encBool encBool)
  have hlinD : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec) × (Bool × Bool) =>
      linD z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idA) eP encSlotList :=
    computable_linD (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hlinCU : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec) × (Bool × Bool) =>
      linCheckU z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idU z.2.1) eP encSlotList :=
    computable_linCheckU (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt)
  have hlinCU' := hlinCU.comp (.fst eP encOptAndOut)
  have hqD := mulOppt_qHComAnd (ea := eP) (lim := fun z => z.1.1.lim)
    (by realize_ppt) (.const 1)
    (by realize_ppt : ComputableInPolyTime (fun z : (MulNetCtx × MulSpec) × Bool × Bool =>
      HComAndInput.queryOpen (linD z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idA)) eP encHComAndInput)
  have hqU := mulOppt_qHComAnd (ea := encProd eP encOptAndOut) (lim := fun w => w.1.1.1.lim)
    (by realize_ppt) (.const 1)
    (by realize_ppt : ComputableInPolyTime
      (fun w : ((MulNetCtx × MulSpec) × Bool × Bool) × Option HComAndOutput =>
        HComAndInput.queryOpen (linCheckU w.1.1.1.c w.1.1.1.κ w.1.1.1.mId w.1.1.2.idU w.1.2.1))
      (encProd eP encOptAndOut) encHComAndInput)
  have hpost : ComputableInPolyTime
      (fun w : (((MulNetCtx × MulSpec) × Bool × Bool) × Option HComAndOutput) ×
          Option HComAndOutput =>
        finish1Post w.1.1.1.1 w.1.1.2.1 w.1.1.2.2 w.1.2 w.2)
      (encProd (encProd eP encOptAndOut) encOptAndOut) encMulNetOut := by
    realize_ppt [finish1Post]
  have hbody : IsOraclePPTOn eP encMulNetOut fun z =>
      mulLow z.1.1.lim (do
        let od ← qHComAnd 1 (.queryOpen (linD z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idA))
        let ou ← qHComAnd 1 (.queryOpen (linCheckU z.1.1.c z.1.1.κ z.1.1.mId z.1.2.idU z.2.1))
        pure (finish1Post z.1.1 z.2.1 z.2.2 od ou)) :=
    mulPartyIface.isOraclePPTOn_lowerWith_bind hqD
      (mulPartyIface.isOraclePPTOn_lowerWith_bind hqU
        (mulPartyIface.isOraclePPTOn_lowerWith_pure (lim := fun w => w.1.1.1.1.lim) hpost))
  dsimp only [mulNetFinish1Word]
  option_match_to_elim
  refine mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases encMulSpec (by realize_ppt) ?_ ctx_ack
  refine mulPartyIface.isOraclePPTOn_lowerWith_optionCases2 encBool encBool
    (by realize_ppt) (by realize_ppt) ?_ (oppt_ack (by realize_ppt))
  refine hbody.congr fun z _ _ _ => ?_
  congr 3
  funext od
  congr 1
  funext ou
  exact finish1_reply_eq _ _ _ od ou

/-! ### Combined `hComMulNetP0Word`, `hComMulNetP1Word`, and `hComMulNetHandleWord` -/

private def p0TagOf : Fin 18 → Fin 10
  | 0 => 0 | 1 => 1 | 6 => 2 | 8 => 3 | 10 => 4
  | 11 => 5 | 13 => 6 | 15 => 7 | 17 => 8 | _ => 9

private def p1TagOf : Fin 18 → Fin 11
  | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3 | 7 => 4 | 9 => 5
  | 12 => 6 | 14 => 7 | 16 => 8 | 17 => 9 | _ => 10

private def isP0Tag : Fin 18 × Fin 2 → Bool
  | (0, _) | (1, _) | (6, _) | (8, _) | (10, _) | (11, _) | (13, _) | (15, _) | (17, 0) => true
  | _ => false

private def p0Branch : Fin 10 → MulNetCtx →
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState)
  | 0 => fun x => mulNetInitRWord x.c x.κ x.mId x.st
  | 1 => fun x => mulNetStartOT0Word x.c x.κ x.mId x.j x.st
  | 2 => fun x => mulNetRespondChal1Word x.c x.κ x.mId x.j x.es x.st
  | 3 => fun x => mulNetSendChal2Word x.c x.κ x.mId x.j x.st
  | 4 => fun x => mulNetVerifyChal2Word x.c x.κ x.mId x.j x.st
  | 5 => fun x => mulNetOpenDWord x.c x.κ x.mId x.st
  | 6 => fun x => mulNetCommitUWord x.c x.κ x.mId x.st
  | 7 => fun x => mulNetFinish0Word x.c x.κ x.mId x.st
  | 8 => fun x => mulNetAbort0Word x.c x.mId x.st
  | 9 => fun x => pure (.ack, x.st)

private def p1Branch : Fin 11 → MulNetCtx →
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState)
  | 0 => fun x => mulNetStartOT1Word x.c x.κ x.mId x.j x.st
  | 1 => fun x => mulNetCommitOT1Word x.c x.κ x.mId x.j x.st
  | 2 => fun x => mulNetCheck0ComWord x.c x.κ x.mId x.j x.st
  | 3 => fun x => mulNetSendChal1Word x.c x.κ x.mId x.j x.st
  | 4 => fun x => mulNetVerifyChal1Word x.c x.κ x.mId x.j x.st
  | 5 => fun x => mulNetRespondChal2Word x.c x.κ x.mId x.j x.es x.st
  | 6 => fun x => mulNetOpenEWord x.c x.κ x.mId x.st
  | 7 => fun x => mulNetCommitVWord x.c x.κ x.mId x.st
  | 8 => fun x => mulNetFinish1Word x.c x.κ x.mId x.st
  | 9 => fun x => mulNetAbort1Word x.c x.mId x.st
  | 10 => fun x => pure (.ack, x.st)

private def mkNetCtx (cap : ℕ → ℕ)
    (x : (PPTParam 2 × HComMulHybridWordState) × MulNetQ) : MulNetCtx :=
  let a := mulNetQArgs x.2
  ⟨cap x.1.1.secParam, x.1.1.secParam, x.1.1.replyBound, a.mId, a.j, a.es, x.1.2⟩

private theorem computable_mkNetCtx {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (mkNetCtx cap) encMulNetCall encMulNetCtx := by
  have ha := computable_mulNetQArgs
  realize_ppt [mkNetCtx]

private theorem oppt_p0Branch (t : Fin 10) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (p0Branch t x) := by
  fin_cases t
  · exact oppt_initR
  · exact oppt_startOT0
  · exact oppt_respondChal1
  · exact oppt_sendChal2
  · exact oppt_verifyChal2
  · exact oppt_openD
  · exact oppt_commitU
  · exact oppt_finish0
  · exact oppt_abortWord _ _ _ (by realize_ppt) (by realize_ppt) (by realize_ppt)
  · exact ctx_ack

private theorem oppt_p1Branch (t : Fin 11) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (p1Branch t x) := by
  fin_cases t
  · exact oppt_startOT1
  · exact oppt_commitOT1
  · exact oppt_check0Com
  · exact oppt_sendChal1
  · exact oppt_verifyChal1
  · exact oppt_respondChal2
  · exact oppt_openE
  · exact oppt_commitV
  · exact oppt_finish1
  · exact oppt_abortWord _ _ _ (by realize_ppt) (by realize_ppt) (by realize_ppt)
  · exact ctx_ack

private theorem oppt_netParty {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (pIdx : Fin 2) {k : ℕ} (tagOf : Fin 18 → Fin k)
    (branch : Fin k → MulNetCtx → ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState))
    (hbranch : ∀ t, IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (branch t x))
    (chalTag : Fin 18)
    (handler : ℕ → ℕ → Finset (Fin 2) → MulNetQ → HComMulHybridWordState →
      ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState))
    (heq_cor : ∀ c κ C q s, pIdx ∈ C →
      handler c κ C q s = pure (if mulNetQTag q == chalTag then .challenge none else .ack, s))
    (heq_hon : ∀ c κ lim C q s, pIdx ∉ C →
      handler c κ C q s = branch (tagOf (mulNetQTag q))
        (let a := mulNetQArgs q; ⟨c, κ, lim, a.mId, a.j, a.es, s⟩)) :
    IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (handler (cap x.1.1.secParam) x.1.1.secParam x.1.1.corrupted x.2 x.1.2) := by
  have hcor : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × MulNetQ =>
        decide (pIdx ∈ x.1.1.corrupted)) encMulNetCall encBool :=
    computable_finset_mem (by realize_ppt)
      (ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) pIdx)
  have ht18 : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × MulNetQ => mulNetQTag x.2)
      encMulNetCall (encFinEnum (Fin 18)) := computable_mulNetQTag.comp (.snd _ _)
  have htk : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × MulNetQ => tagOf (mulNetQTag x.2))
      encMulNetCall (encFinEnum (Fin k)) := (ComputableInPolyTime.of_finite tagOf).comp ht18
  have hskip : IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (pure (if mulNetQTag x.2 == chalTag then .challenge none else .ack, x.1.2)) :=
    mulPartyIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)
  have hhon := IsOraclePPTOn.finite_cases htk
    (branch := fun t x => mulLow x.1.1.replyBound (branch t (mkNetCtx cap x)))
    fun t => (hbranch t).preprocess (computable_mkNetCtx hcap)
  refine (mulPartyIface.isOraclePPTOn_lowerWith_cond hcor hskip hhon).congr
    fun ⟨⟨p, s⟩, q⟩ _ _ _ => ?_
  by_cases hcorIdx : pIdx ∈ p.corrupted
  · simp only [hcorIdx, decide_true, ↓reduceIte,
      heq_cor (cap p.secParam) p.secParam p.corrupted q s hcorIdx]
  · simp only [hcorIdx, decide_false, Bool.false_eq_true, ↓reduceIte,
      heq_hon (cap p.secParam) p.secParam p.replyBound p.corrupted q s hcorIdx]
    rfl

private theorem oppt_hComMulNetP0Word {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulNetP0Word (cap x.1.1.secParam) x.1.1.secParam x.1.1.corrupted x.2 x.1.2) :=
  oppt_netParty hcap 0 p0TagOf p0Branch oppt_p0Branch 8 hComMulNetP0Word
    (fun c κ C q s h0 => by
      cases q <;> simp [hComMulNetP0Word, h0, mulNetQTag, mulNetQWireTag, mulNetQEquiv, tagOf1,
        tagOf2])
    (fun c κ lim C q s h0 => by
      cases q <;> simp [hComMulNetP0Word, h0, p0TagOf, p0Branch, mulNetQTag, mulNetQArgs,
        mulNetQWireTag, mulNetQWireArgs, mulNetQEquiv, tagOf1, tagOf2])

private theorem oppt_hComMulNetP1Word {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulNetP1Word (cap x.1.1.secParam) x.1.1.secParam x.1.1.corrupted x.2 x.1.2) :=
  oppt_netParty hcap 1 p1TagOf p1Branch oppt_p1Branch 5 hComMulNetP1Word
    (fun c κ C q s h1 => by
      cases q <;> simp [hComMulNetP1Word, h1, mulNetQTag, mulNetQWireTag, mulNetQEquiv, tagOf1,
        tagOf2])
    (fun c κ lim C q s h1 => by
      cases q <;> simp [hComMulNetP1Word, h1, p1TagOf, p1Branch, mulNetQTag, mulNetQArgs,
        mulNetQWireTag, mulNetQWireArgs, mulNetQEquiv, tagOf1, tagOf2])

/-- Combined outer-network handler `hComMulNetHandleWord` is uniform strict oracle PPT over
`mulPartyIface`. -/
theorem oppt_hComMulNetHandleWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulNetHandleWord (cap x.1.1.secParam) x.1.1.secParam x.1.1.corrupted x.2 x.1.2) := by
  have ht := computable_mulNetQTag
  have ha := computable_mulNetQArgs
  have htp : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × MulNetQ =>
        (mulNetQTag x.2, (mulNetQArgs x.2).party))
      encMulNetCall (encProd (encFinEnum (Fin 18)) (encFinEnum (Fin 2))) := by realize_ppt
  have hisP0 := (ComputableInPolyTime.of_finite (encOut := encBool) isP0Tag).comp htp
  refine (mulPartyIface.isOraclePPTOn_lowerWith_cond hisP0 (oppt_hComMulNetP0Word hcap)
      (oppt_hComMulNetP1Word hcap)).congr fun ⟨⟨_, _⟩, q⟩ _ _ _ => ?_
  cases q with
  | abortParty _ i => fin_cases i <;> rfl
  | _ => rfl

end Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal

end
