/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredReduction
import CslibFrontier.Computability.Complexity.Classes.IP.AdviceProver
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.ClaimVerifier
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Interpolation
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The checker of the anchored language

The checker of the structured language of [MurrayWilliams2018], in the style of [Santhanam2009] and
[TrevisanVadhan2007], for the anchored language `Cslib.Complexity.QBFProtocol.anchoredLanguage`.
This is the property of Theorem 2.2 that Theorem 3.1 uses of the same-length checker: it is
polynomial-time, accepts a word of the language with the code of any circuit for the language at
its length, with perfect completeness, and it is sound on every word outside the language, against
every code (not on the words of the language). The checker decodes the word `y` as a valid anchored
instance, reads the value of the instance from the circuit, and checks it by running the machine
verifier of [Shamir1992] and [Shen1992] on the claim, against the prover that answers every message
by values read from the circuit. The machine of the verifier reads a number of coins that depends
on the value read from the circuit; it is bounded by a polynomial in the length of the word, and
the checker reads the first of a fixed polynomial number of coins. `PSPACE` membership, which
Theorem 2.2 also states, is not proved (open under #889).

## Main results

* `Cslib.Complexity.QBFProtocol.exists_checker_anchoredLanguage`: a polynomial-time checker for the
  anchored language with a polynomial number of coins, with perfect completeness and soundness
  error at most `1 / 3`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorems 2.2 and 3.1
* [R. Santhanam, *Circuit lower bounds for Merlin–Arthur classes*][Santhanam2009]
* [L. Trevisan, S. Vadhan, *Pseudorandomness and average-case complexity via uniform
  reductions*][TrevisanVadhan2007]
* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [A. Shen, *IP = SPACE: simplified proof*][Shen1992]
-/

public section

namespace Cslib.Complexity.QBFProtocol

open Cslib.Logic.PL Turing.MultiTapeTM Machine
open Cslib.Circuits.Boolean (evalCircuitWord computableInPolyTime_evalCircuitWord)

/-! ### The words of messages -/

/-- The number of tokens of the formulas of a message of the machine. -/
private def msgLen (q : List Bool) : ℕ := (frames (undelimit q)).length

/-- The decoder of the points of the messages of the machine. -/
private def ptDecoder : Decoder encPt := Decoder.list (Decoder.pair Decoder.nat Decoder.unary)

/-- The values of the point of a message of the machine, in the order of its variables. -/
private def msgPt (q : List Bool) : List ℕ := (ptDecoder.decode (dropDelimited q)).map Prod.snd

/-! ### The reply of the oracle prover -/

/-- The values of the reply to a query about a binary connective at the block `s`, `l`: the values
of the two arguments, read from the circuit. -/
private def binVals (ev : List Bool → Bool) (c : List Bool) (k : ℕ) (ψ : QBF ℕ) (s l : ℕ)
    (pt : List ℕ) : List ℕ :=
  [queryValue ev c k ψ (s + 1) (leftLen ψ s) pt,
    queryValue ev c k ψ (s + 1 + leftLen ψ s) (l - 1 - leftLen ψ s) pt]

/-- The values of the reply to a query about an operator at the block `s`, `l`: the coefficients
of the polynomial of degree at most `D` that takes at `0, …, D` the values of the body at the
point with the variable of the operator set to them, read from the circuit. -/
private def opVals (ev : List Bool → Bool) (c : List Bool) (k : ℕ) (ψ : QBF ℕ) (s l : ℕ)
    (pt : List ℕ) : List ℕ :=
  interpMod (modulus ψ) (loopInput ψ).degree
    ((List.range ((loopInput ψ).degree + 1)).map fun z =>
      queryValue ev c k ψ (s + 1) (l - 1)
        (ValueInstance.setPoint ⟨loopInput ψ, pt, 0⟩ (headTok ψ s).2 z))

/-- The values of the reply to a query about a node of the given kind. -/
private def replyValsOf (ev : List Bool → Bool) (c : List Bool) (k : ℕ) (ψ : QBF ℕ) (s l : ℕ)
    (pt : List ℕ) : ArithQBF.Kind → List ℕ
  | .and | .or => binVals ev c k ψ s l pt
  | .ex | .all | .lin => opVals ev c k ψ s l pt
  | _ => []

/-- **The values of the reply of the oracle prover** to a query about the block `s`, `l` of the
tokens of the arithmetization at the point `pt`: for a binary connective the values of its two
arguments, for an operator the coefficients of the interpolating polynomial of the body, read
from the circuit code `c` with the evaluator `ev` at the input length `k`, and none for the other
nodes. -/
private def replyVals (ev : List Bool → Bool) (c : List Bool) (k : ℕ) (ψ : QBF ℕ) (s l : ℕ)
    (pt : List ℕ) : List ℕ :=
  replyValsOf ev c k ψ s l pt (headTok ψ s).1

/-- The reply of the oracle prover for the instance `I`, to the message `p.2`, with the advice
`p.1`. -/
private noncomputable def oracleBody (p : List Bool × List Bool) (I : AnchoredInstance) :
    List Bool :=
  encodeReply (modulus I.formula)
    (replyVals evalCircuitWord (dropDelimited p.1) (undelimit p.1).length I.formula
      (I.start + I.len - msgLen p.2)
    (firstLen ((loopInput I.formula).tokens.drop (I.start + I.len - msgLen p.2))) (msgPt p.2))

/-- **The oracle prover.** Given the word `y` and the code `w` of the circuit as the advice
`encProd encBits encBits (y, w)`, and a message of the machine, it reads the instance of `y`,
locates the block of the message at the end of the block of the instance, and replies with the
values that the circuit gives for that block at the point of the message. -/
private noncomputable def oracleReply (adv q : List Bool) : List Bool :=
  withInstance (stripWord (undelimit adv)).tail [] (oracleBody (adv, q))

/-! ### The claim -/

/-- **The claim of the machine for an anchored instance** with the value `v`: the parameters of the
machine on `ψ` with the tokens of the block, and the claim that the value is `v` at the point. -/
private def claimOf (ψ : QBF ℕ) (s l : ℕ) (pt : List ℕ) (v : ℕ) : ClaimInput :=
  ⟨{ loopInput ψ with tokens := ((loopInput ψ).tokens.drop s).take l },
    ⟨(loopInput ψ).xs.map fun x => (x, lookupPt ((loopInput ψ).xs.zip pt) x % modulus ψ), v⟩⟩

/-! ### The checker -/

/-- A fraction `a / b` of natural numbers that is at most `1 / 3` has `3 * a ≤ b`. -/
private theorem three_mul_le_of_div_le {a b : ℕ} (hb : b ≠ 0) (h : (a : ENNReal) / b ≤ 1 / 3) :
    3 * a ≤ b := by
  rw [show (1 / 3 : ENNReal) = ((1 : ℕ) : ENNReal) / ((3 : ℕ) : ENNReal) by norm_num,
    ENNReal.natCast_div_le_natCast_div_iff hb (by norm_num)] at h
  omega

/-- The arguments of the checker: the word of an instance, the code of a circuit and the coins. -/
private structure ChkArgs where
  /-- The word of the arguments of the checker. -/
  word : List Bool
  /-- The circuit code of the arguments of the checker. -/
  code : List Bool
  /-- The coins of the arguments of the checker. -/
  coins : List Bool

/-- The encoding of the arguments of the checker: `(word, code, coins)` in field order as
`encProd encBits (encProd encBits encBits)`. -/
private enc_structure encChkArgs : ChkArgs where
  word : encBits,
  code : encBits,
  coins : encBits

/-- The input of the verdict: the checker arguments and the decoded anchored instance. -/
private structure ChkIn where
  /-- The word, circuit code, and coins. -/
  args : ChkArgs
  /-- The decoded anchored instance. -/
  inst : AnchoredInstance

/-- The encoding of the input of the verdict: `(args, inst)` in field order as
`encProd encChkArgs encAnchoredUnary`. -/
private enc_structure encChkIn : ChkIn where
  args : encChkArgs,
  inst : encAnchoredUnary

section Checker

variable {k : ℕ} {Control : Type} [Finite Control] (M : Turing.MultiTapePTM k Bool Control Unit)
  (cc d : ℕ)

/-- The oracle prover as a function of the advice, the history and the message; it ignores the
history. -/
private noncomputable def oracleG : List Bool × (Interaction.History × List Bool) → List Bool
  | (adv, _, q) => oracleReply adv q

/-- The cap on the length of the replies: a polynomial in the length of the input of the
machine, above every honest reply. -/
private noncomputable def replyCap : Polynomial ℕ := (Polynomial.X + 1) ^ 2

/-- **The run of the machine against the oracle prover** on the input `x` with the coins `r`:
whether it accepts. -/
private noncomputable def runAccepts (adv x r : List Bool) : Bool :=
  decide ((Interaction.directRunState M
    (fun h q => (oracleG (adv, (h, q))).take (replyCap.eval x.length)) x r).config.tapes.output =
      [true])

/-- The value of the instance read from the circuit. -/
private noncomputable def readValue (x : ChkArgs) (I : AnchoredInstance) : ℕ :=
  queryValue evalCircuitWord x.code x.word.length I.formula I.start I.len I.point

/-- The number of coins of the run for the instance `I`: `cc * (n + 1) ^ d` for the length `n` of
the word of the claim of its value read from the circuit. -/
private noncomputable def coinCount (x : ChkArgs) (I : AnchoredInstance) : ℕ :=
  cc * ((encClaimInput (claimOf I.formula I.start I.len I.point (readValue x I))).length + 1) ^ d

/-- The checks of the checker that do not involve the coins: the instance is valid, its word is
the one after the leading `true`s, and the bit of the value read from the circuit is set. -/
private noncomputable def chkGuard (x : ChkArgs) (I : AnchoredInstance) : Bool :=
  validB I && decide (encAnchored I = (stripWord x.word).tail) && (readValue x I).testBit I.bit

/-- The verdict of the checker on the instance `I` of the word `x.word`, with the circuit code
`x.code` and the coins `x.coins`. -/
private noncomputable def chkOnInstance (x : ChkArgs) (I : AnchoredInstance) : Bool :=
  chkGuard x I &&
    runAccepts M (encProd encBits encBits (x.word, x.code))
      (encClaimInput (claimOf I.formula I.start I.len I.point (readValue x I)))
      (x.coins.take (coinCount cc d x I))

/-- **The checker** on a word `y`, the code `w` of a circuit and the coins `ρ`. A word of `true`s
is accepted. Otherwise the word after them must be that of a valid instance whose bit is set in
the value read from the circuit, and the machine verifier, run on the claim of that value against
the prover that answers by values read from the circuit, must accept on the first coins. -/
private noncomputable def chk (x : ChkArgs) : Bool :=
  if (stripWord x.word).headD true then true
  else withInstance (stripWord x.word).tail false (chkOnInstance M cc d x)

end Checker

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The number of tokens of the formulas of a message is computable in polynomial time. -/
private theorem computableInPolyTime_msgLen {q : γ → List Bool}
    (hq : ComputableInPolyTime q encIn encBits) :
    ComputableInPolyTime (fun x => msgLen (q x)) encIn encUnary := by
  have _ := computableInPolyTime_frames
  polytime [msgLen]

attribute [local fun_prop] computableInPolyTime_msgLen

/-- The values of the point of a message are computable in polynomial time. -/
private theorem computableInPolyTime_msgPt {q : γ → List Bool}
    (hq : ComputableInPolyTime q encIn encBits) :
    ComputableInPolyTime (fun x => msgPt (q x)) encIn (encList encUnary) :=
  ((ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encUnary)).comp
    (ptDecoder.computableInPolyTime.comp ComputableInPolyTime.dropDelimited)).comp hq

/-- The word after the leading `true`s is computable in polynomial time. -/
private theorem computableInPolyTime_stripWord {y : γ → List Bool}
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun x => stripWord (y x)) encIn encBits :=
  ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.dropWhileWithInput (xs := y)
    (pred := fun _ b => decide (b = true)) (ComputableInPolyTime.bitsToList.comp hy) (by polytime))

/-- The coefficients of the reply of a binary connective are computable in polynomial time. -/
private theorem computableInPolyTime_binVals {ev : List Bool → Bool}
    (hev : ComputableInPolyTime ev encBits encBool) {c : γ → List Bool} {k s l : γ → ℕ}
    {ψ : γ → QBF ℕ} {pt : γ → List ℕ} (hc : ComputableInPolyTime c encIn encBits)
    (hk : ComputableInPolyTime k encIn encUnary) (hψ : ComputableInPolyTime ψ encIn encQBF)
    (hs : ComputableInPolyTime s encIn encUnary) (hl : ComputableInPolyTime l encIn encUnary)
    (hpt : ComputableInPolyTime pt encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => binVals ev (c x) (k x) (ψ x) (s x) (l x) (pt x)) encIn
      (encList encUnary) := by
  have _ := computableInPolyTime_queryValue hev hc hk hψ (by polytime) (by polytime) hpt
  have _ := computableInPolyTime_queryValue hev hc hk hψ
    (s := fun x => s x + 1 + leftLen (ψ x) (s x))
    (l := fun x => l x - 1 - leftLen (ψ x) (s x)) (by polytime) (by polytime) hpt
  polytime [binVals]

/-- The values of the reply of an operator are computable in polynomial time. -/
private theorem computableInPolyTime_opVals {ev : List Bool → Bool}
    (hev : ComputableInPolyTime ev encBits encBool) {c : γ → List Bool} {k s l : γ → ℕ}
    {ψ : γ → QBF ℕ} {pt : γ → List ℕ} (hc : ComputableInPolyTime c encIn encBits)
    (hk : ComputableInPolyTime k encIn encUnary) (hψ : ComputableInPolyTime ψ encIn encQBF)
    (hs : ComputableInPolyTime s encIn encUnary) (hl : ComputableInPolyTime l encIn encUnary)
    (hpt : ComputableInPolyTime pt encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => opVals ev (c x) (k x) (ψ x) (s x) (l x) (pt x)) encIn
      (encList encUnary) := by
  unfold opVals
  have hdeg : ComputableInPolyTime (fun x => (loopInput (ψ x)).degree) encIn encUnary :=
    encParams_degree_polyTime (encLoopInput_toParams_polyTime (computableInPolyTime_loopInput hψ))
  have hvals : ComputableInPolyTime (fun x => (List.range ((loopInput (ψ x)).degree + 1)).map
      fun z => queryValue ev (c x) (k x) (ψ x) (s x + 1) (l x - 1)
        (ValueInstance.setPoint ⟨loopInput (ψ x), pt x, 0⟩ (headTok (ψ x) (s x)).2 z)) encIn
      (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput (f := fun x z => queryValue ev (c x) (k x) (ψ x)
      (s x + 1) (l x - 1)
      (ValueInstance.setPoint ⟨loopInput (ψ x), pt x, 0⟩ (headTok (ψ x) (s x)).2 z))
      (by polytime) ?_
    refine computableInPolyTime_queryValue hev (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) ?_
    exact computableInPolyTime_setPoint (J := fun p : γ × ℕ => ⟨loopInput (ψ p.1), pt p.1, 0⟩)
      (by polytime) (by polytime) (by polytime) (by polytime)
  exact computableInPolyTime_interpMod (computableInPolyTime_modulus hψ) hdeg hvals

/-- The values of the reply of the oracle prover are computable in polynomial time. -/
private theorem computableInPolyTime_replyVals {ev : List Bool → Bool}
    (hev : ComputableInPolyTime ev encBits encBool) {c : γ → List Bool} {k s l : γ → ℕ}
    {ψ : γ → QBF ℕ} {pt : γ → List ℕ} (hc : ComputableInPolyTime c encIn encBits)
    (hk : ComputableInPolyTime k encIn encUnary) (hψ : ComputableInPolyTime ψ encIn encQBF)
    (hs : ComputableInPolyTime s encIn encUnary) (hl : ComputableInPolyTime l encIn encUnary)
    (hpt : ComputableInPolyTime pt encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => replyVals ev (c x) (k x) (ψ x) (s x) (l x) (pt x)) encIn
      (encList encUnary) := by
  unfold replyVals
  refine ComputableInPolyTime.finite_cases (branch := fun (kk : ArithQBF.Kind) x =>
    replyValsOf ev (c x) (k x) (ψ x) (s x) (l x) (pt x) kk) (by polytime) fun kk => ?_
  cases kk <;> simp only [replyValsOf]
  · exact .const []
  · exact .const []
  · exact .const []
  · exact .const []
  · exact computableInPolyTime_binVals hev hc hk hψ hs hl hpt
  · exact computableInPolyTime_binVals hev hc hk hψ hs hl hpt
  · exact computableInPolyTime_opVals hev hc hk hψ hs hl hpt
  · exact computableInPolyTime_opVals hev hc hk hψ hs hl hpt
  · exact computableInPolyTime_opVals hev hc hk hψ hs hl hpt

/-- A reply is computable in polynomial time from its values. -/
private theorem computableInPolyTime_encodeReply {p : γ → ℕ} {l : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => encodeReply (p x) (l x)) encIn encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary) hl
    (Cslib.Complexity.binaryWord_polyTime (computableInPolyTime_width (hp.comp (.fst _ _)))
      (by polytime))

/-- The reply of the oracle prover for a given instance is computable in polynomial time. -/
private theorem computableInPolyTime_oracleBody :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × AnchoredInstance =>
      oracleBody p.1 p.2) (encProd (encProd encBits encBits) encAnchoredUnary) encBits := by
  unfold oracleBody
  have hψ : ComputableInPolyTime (fun p : (List Bool × List Bool) × AnchoredInstance =>
      p.2.formula) (encProd (encProd encBits encBits) encAnchoredUnary) encQBF := by polytime
  exact computableInPolyTime_encodeReply (computableInPolyTime_modulus hψ)
    (computableInPolyTime_replyVals computableInPolyTime_evalCircuitWord (by polytime)
      (by polytime) hψ (by polytime) (computableInPolyTime_firstLen.comp (by polytime))
      (computableInPolyTime_msgPt (by polytime)))

/-- The oracle prover is computable in polynomial time. -/
private theorem computableInPolyTime_oracleReply :
    ComputableInPolyTime (fun p : List Bool × List Bool => oracleReply p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold oracleReply
  exact computableInPolyTime_withInstance (f := fun p I => oracleBody p I)
    (ComputableInPolyTime.bitsTail.comp (computableInPolyTime_stripWord (by polytime)))
    (.const []) computableInPolyTime_oracleBody

/-- The claim of an instance is computable in polynomial time. -/
private theorem computableInPolyTime_claimOf {ψ : γ → QBF ℕ} {s l v : γ → ℕ}
    {pt : γ → List ℕ} (hψ : ComputableInPolyTime ψ encIn encQBF)
    (hs : ComputableInPolyTime s encIn encUnary) (hl : ComputableInPolyTime l encIn encUnary)
    (hpt : ComputableInPolyTime pt encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => claimOf (ψ x) (s x) (l x) (pt x) (v x)) encIn
      encClaimInput := by
  have _ := computableInPolyTime_loopInput hψ
  have _ := computableInPolyTime_lookupPt
    (by polytime : ComputableInPolyTime (fun p : γ × ℕ => (loopInput (ψ p.1)).xs.zip (pt p.1))
      (encProd encIn encNat) encPt) (.snd _ _)
  have _ := computableInPolyTime_modulus (hψ.comp (.fst encIn encNat))
  polytime [claimOf]

section Checker

variable {k : ℕ} {Control : Type} [Finite Control] (M : Turing.MultiTapePTM k Bool Control Unit)
  (cc d : ℕ)

/-- The oracle prover, as a function of the advice, the history and the message, is computable in
polynomial time. -/
private theorem computableInPolyTime_oracleG :
    ComputableInPolyTime oracleG
      (encProd encBits (encProd Interaction.encHistory encBits)) encBits :=
  ComputableInPolyTime.comp (f := fun p : List Bool × List Bool => oracleReply p.1 p.2)
    (g := fun z : List Bool × (Interaction.History × List Bool) => (z.1, z.2.2))
    computableInPolyTime_oracleReply (by polytime)

open scoped Interaction in
/-- The run against the oracle prover is computable in polynomial time. -/
private theorem computableInPolyTime_runAccepts :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      runAccepts M p.2.2 p.1 p.2.1) (encProd encBits (encProd encBits encBits)) encBool := by
  have _ := Interaction.computableInPolyTime_directRunState M computableInPolyTime_oracleG replyCap
  polytime [runAccepts]

/-- The value read from the circuit is computable in polynomial time. -/
private theorem computableInPolyTime_readValue :
    ComputableInPolyTime (fun p : ChkIn => readValue p.args p.inst) encChkIn encUnary :=
  computableInPolyTime_queryValue computableInPolyTime_evalCircuitWord (by polytime)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)

/-- The word of the claim of the machine is computable in polynomial time. -/
private theorem computableInPolyTime_claimWord :
    ComputableInPolyTime (fun p : ChkIn =>
      encClaimInput (claimOf p.inst.formula p.inst.start p.inst.len p.inst.point
        (readValue p.args p.inst)))
      encChkIn encBits :=
  ComputableInPolyTime.encoding_comp (computableInPolyTime_claimOf (by polytime) (by polytime)
    (by polytime) (by polytime) computableInPolyTime_readValue)

/-- The number of coins is computable in polynomial time. -/
private theorem computableInPolyTime_coinCount :
    ComputableInPolyTime (fun p : ChkIn => coinCount cc d p.args p.inst) encChkIn encUnary := by
  have _ := computableInPolyTime_claimWord
  polytime [coinCount]

/-- The run of the machine in the verdict is computable in polynomial time. -/
private theorem computableInPolyTime_chkRun :
    ComputableInPolyTime (fun p : ChkIn =>
      runAccepts M (encProd encBits encBits (p.args.word, p.args.code))
        (encClaimInput (claimOf p.inst.formula p.inst.start p.inst.len p.inst.point
          (readValue p.args p.inst)))
        (p.args.coins.take (coinCount cc d p.args p.inst))) encChkIn encBool := by
  have _ := computableInPolyTime_claimWord
  have _ := computableInPolyTime_coinCount cc d
  have _ := computableInPolyTime_runAccepts M
  have _ : ComputableInPolyTime
      (fun p : ChkIn => encProd encBits encBits (p.args.word, p.args.code)) encChkIn encBits :=
    ComputableInPolyTime.encoding_comp (f := fun p : ChkIn => (p.args.word, p.args.code))
      (by polytime)
  polytime

/-- The verdict of the checker on the instance is computable in polynomial time. -/
private theorem computableInPolyTime_chkOnInstance :
    ComputableInPolyTime (fun p : ChkIn => chkOnInstance M cc d p.args p.inst)
      encChkIn encBool := by
  have _ := computableInPolyTime_stripWord (encIn := encChkIn) (y := fun p : ChkIn => p.args.word)
    (by polytime)
  have _ := ComputableInPolyTime.unary_testBit' computableInPolyTime_readValue
    (by polytime : ComputableInPolyTime (fun p : ChkIn => p.inst.bit) encChkIn encUnary)
  have _ := computableInPolyTime_encAnchored (by polytime : ComputableInPolyTime
    (fun p : ChkIn => p.inst) encChkIn encAnchoredUnary)
  have _ := computableInPolyTime_validB (by polytime : ComputableInPolyTime
    (fun p : ChkIn => p.inst) encChkIn encAnchoredUnary)
  have _ := computableInPolyTime_chkRun M cc d
  polytime [chkOnInstance, chkGuard]

/-- **The checker is computable in polynomial time.** -/
private theorem computableInPolyTime_chk :
    ComputableInPolyTime (chk M cc d) encChkArgs encBool := by
  have hstrip := computableInPolyTime_stripWord (encIn := encChkArgs)
    (y := fun x : ChkArgs => x.word) (by polytime)
  have _ := computableInPolyTime_withInstance (f := fun x I => chkOnInstance M cc d x I)
    (ComputableInPolyTime.bitsTail.comp hstrip) (.const false)
    (((computableInPolyTime_chkOnInstance M cc d).comp
      (encChkIn_mk_polyTime (.fst encChkArgs encAnchoredUnary)
        (.snd encChkArgs encAnchoredUnary))).of_enc_eq fun _ => rfl)
  polytime [chk]

end Checker

end PolyTime

/-! ### Semantics: reading the values from a correct circuit -/

section Semantics

open Cslib.Circuits Cslib.Circuits.Boolean

/-- The values of the point `r` on the variables `xs`, in order, as the point of an instance. -/
private def ptOf {p : ℕ} (xs : List ℕ) (r : ℕ → ZMod p) : List ℕ := xs.map fun x => (r x).val

/-- The point `ptOf xs r` has one value for every variable of `xs`. -/
private theorem length_ptOf {p : ℕ} (xs : List ℕ) (r : ℕ → ZMod p) :
    (ptOf xs r).length = xs.length := by
  simp [ptOf]

/-- The values of the point `ptOf xs r` are below the modulus of the formula. -/
private theorem ptOf_lt (ψ : QBF ℕ) (xs : List ℕ) (r : ℕ → ZMod (loopInput ψ).modulus) :
    ∀ v ∈ ptOf xs r, v < modulus ψ := by
  intro v hv
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
  rw [← modulus_loopInput]
  exact ZMod.val_lt _

/-- The assignment of the instance with the point `ptOf xs r` is `r` on the variables of `xs`. -/
private theorem pointFun_ptOf {ψ : QBF ℕ} {s l b : ℕ} {r : ℕ → ZMod (loopInput ψ).modulus} {w : ℕ}
    (hw : w ∈ (loopInput ψ).xs) :
    (⟨ψ, s, l, ptOf (loopInput ψ).xs r, b⟩ : AnchoredInstance).toValue.pointFun w = r w := by
  change ((lookupPt ((loopInput ψ).xs.zip (ptOf (loopInput ψ).xs r)) w : ℕ) :
    ZMod (loopInput ψ).modulus) = r w
  rw [ptOf, ← List.map_prod_left_eq_zip]
  have := lookupPt_canonPt r hw
  unfold canonPt at this
  rw [this, ZMod.natCast_zmod_val]

/-- The value of a formula at the point `ptOf xs r` is its value at `r`, when its variables lie in
`xs`. -/
private theorem value_ptOf {ψ : QBF ℕ} {s l b : ℕ} {e : ArithQBF ℕ}
    (hvars : ∀ w ∈ e.vars, w ∈ (loopInput ψ).xs) (r : ℕ → ZMod (loopInput ψ).modulus) :
    (⟨ψ, s, l, ptOf (loopInput ψ).xs r, b⟩ : AnchoredInstance).toValue.value e = e.eval r :=
  ArithQBF.eval_congr e (fun w hw => pointFun_ptOf (hvars w hw))

/-- Setting the variable `v` of `xs` to `z < p` in the point `ptOf xs r` of a value instance. -/
private theorem setPoint_ptOf {p : ℕ} (J : ValueInstance) (r : ℕ → ZMod p)
    (hJ : J.point = ptOf J.input.xs r) (v z : ℕ) (hz : z < p) :
    J.setPoint v z = ptOf J.input.xs (Function.update r v (z : ZMod p)) := by
  unfold ValueInstance.setPoint
  rw [hJ]
  unfold ptOf
  rw [← List.map_prod_left_eq_zip, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  by_cases h : x = v
  · subst h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hz]
  · simp [h]

/-- The value of a block read from a correct circuit is the true value. -/
private theorem queryValue_eq_value {ev : List Bool → Bool} {c : List Bool} {k : ℕ}
    {ψ : QBF ℕ} {s l : ℕ}
    {pt : List ℕ} {e : ArithQBF ℕ}
    (hD : ∀ w : List Bool, w.length = k → (ev (c ++ w) = true ↔ w ∈ anchoredLanguage))
    (hf : (⟨ψ, s, l, pt, 0⟩ : AnchoredInstance).IsFor e) (hc : ψ.Closed)
    (hlen : pt.length = (loopInput ψ).xs.length) (hlt : ∀ v ∈ pt, v < modulus ψ)
    (hk : anchoredLength ψ l < k) :
    queryValue ev c k ψ s l pt = ((⟨ψ, s, l, pt, 0⟩ : AnchoredInstance).toValue.value e).val := by
  refine queryValue_eq hD hf (fun j hj => AnchoredInstance.IsFor.valid
    (I := ⟨ψ, s, l, pt, j⟩) hf hc hlen hlt hj) fun j hj => ?_
  rw [length_encAnchored (AnchoredInstance.IsFor.valid (I := ⟨ψ, s, l, pt, j⟩) hf hc hlen hlt hj)]
  exact hk

/-- **The setting of a correct circuit**: a valid instance for `e` whose word is shorter than the
length `k` of the inputs of a circuit with the code `c` that decides the anchored language. -/
private structure Setting (c : List Bool) (k : ℕ) (I : AnchoredInstance) (e : ArithQBF ℕ) :
    Prop where
  /-- The instance is valid. -/
  valid : I.Valid
  /-- The block of the instance is that of `e`. -/
  isFor : I.IsFor e
  /-- The circuit decides the anchored language on the words of length `k`. -/
  circuit : ∀ w : List Bool, w.length = k →
    (evalCircuitWord (c ++ w) = true ↔ w ∈ anchoredLanguage)
  /-- The word of the instance is shorter than `k`. -/
  small : (encAnchored I).length < k

/-- In the setting of a correct circuit, the value of a block is the true value. -/
private theorem Setting.value_eq {c : List Bool} {k : ℕ} {I : AnchoredInstance} {e : ArithQBF ℕ}
    (hS : Setting c k I e) {s' l' : ℕ} {e' : ArithQBF ℕ}
    (r : ℕ → ZMod (loopInput I.formula).modulus)
    (hf : (⟨I.formula, s', l', ptOf (loopInput I.formula).xs r, 0⟩ : AnchoredInstance).IsFor e')
    (hl : l' ≤ I.len) (hvars : ∀ w ∈ e'.vars, w ∈ (loopInput I.formula).xs) :
    queryValue evalCircuitWord c k I.formula s' l' (ptOf (loopInput I.formula).xs r) =
      (e'.eval r).val := by
  have hk : anchoredLength I.formula l' < k := by
    have := hS.small
    rw [length_encAnchored hS.valid] at this
    unfold anchoredLength at this ⊢
    omega
  rw [queryValue_eq_value hS.circuit hf hS.valid.closed (length_ptOf _ _)
    (ptOf_lt _ _ _) hk, value_ptOf hvars]
  rfl

/-- The tokens of the block of a suffix query lie inside the block of the instance. -/
private theorem Setting.block {c : List Bool} {k : ℕ} {I : AnchoredInstance} {e : ArithQBF ℕ}
    (hS : Setting c k I e) {e' : ArithQBF ℕ} {rest : List (ArithQBF.Kind × ℕ)}
    (hq : e'.tokens ++ rest <:+ e.tokens) :
    ∃ rest₂, (loopInput I.formula).tokens.drop
        (I.start + I.len - (e'.tokens ++ rest).length) = e'.tokens ++ rest₂ ∧
      (e'.tokens ++ rest).length ≤ I.len := by
  obtain ⟨pre, hpre⟩ := hq
  obtain ⟨rest₀, hd, hl⟩ := hS.isFor
  have hlen : pre.length + (e'.tokens ++ rest).length = I.len := by
    have : e.tokens.length = pre.length + (e'.tokens ++ rest).length := by
      rw [← hpre, List.length_append]
    omega
  have hs : I.start + I.len - (e'.tokens ++ rest).length = I.start + pre.length := by omega
  refine ⟨rest ++ rest₀, ?_, by omega⟩
  rw [hs, ← List.drop_drop, hd, ← hpre, List.append_assoc, List.drop_left, List.append_assoc]

/-- **A block that is that of a formula is a valid instance of the value language**: for a closed
formula `ψ`, the instance of the block that begins with the tokens of `e'`, with the length of
`e'` and any point `ptOf xs r`, is valid for `e'`. -/
private theorem validFor_ptOf {ψ : QBF ℕ} (hc : ψ.Closed) {s : ℕ} {e' : ArithQBF ℕ}
    {rest : List (ArithQBF.Kind × ℕ)} (hd : (loopInput ψ).tokens.drop s = e'.tokens ++ rest)
    (r : ℕ → ZMod (loopInput ψ).modulus) :
    (⟨ψ, s, e'.tokens.length, ptOf (loopInput ψ).xs r, 0⟩ : AnchoredInstance).toValue.ValidFor
      e' := by
  have hf : (⟨ψ, s, e'.tokens.length, ptOf (loopInput ψ).xs r, 0⟩ : AnchoredInstance).IsFor e' :=
    ⟨rest, hd, rfl⟩
  have hv := hf.valid hc (length_ptOf _ r) (ptOf_lt ψ _ r) (prime_modulus ψ).1.pos
  obtain ⟨e'', hs, hf''⟩ := hv.exists_isFor
  obtain rfl := hf''.unique hf
  exact hv.validFor hs hf

/-- The claim of an instance is the claim of the machine of its value, at its point. -/
private theorem claimOf_eq (I : AnchoredInstance) (v : ℕ) :
    claimOf I.formula I.start I.len I.point v =
      ⟨I.toValue.input, ⟨canonPt I.toValue.input.xs I.toValue.pointFun, v⟩⟩ := by
  have hm : I.toValue.input.modulus = modulus I.formula := modulus_loopInput _
  refine congrArg₂ ClaimInput.mk rfl ?_
  congr 1
  unfold canonPt
  refine List.map_congr_left fun x _ => ?_
  change (x, lookupPt ((loopInput I.formula).xs.zip I.point) x % modulus I.formula) =
    (x, (((lookupPt ((loopInput I.formula).xs.zip I.point) x : ℕ) :
      ZMod I.toValue.input.modulus)).val)
  rw [ZMod.val_natCast, hm]

/-- The number of tokens of the formulas of the message of a query. -/
private theorem msgLen_queryMessage (J : LoopInput) (q : QueryAt (ZMod J.modulus)) :
    msgLen (queryMessage J q) = (q.formula.tokens ++ q.rest).length := by
  rw [msgLen, queryMessage, undelimit_encProd, frames_encList, List.length_map]

/-- The values of the point of the message of a query. -/
private theorem msgPt_queryMessage (J : LoopInput) (q : QueryAt (ZMod J.modulus)) :
    msgPt (queryMessage J q) = ptOf J.xs q.point := by
  unfold msgPt queryMessage
  rw [dropDelimited_encProd, ptDecoder.decode_enc]
  simp [canonPt, ptOf, List.map_map, Function.comp_def]

/-- The reply of the oracle prover, from the instance of the word. -/
private theorem oracleReply_eq {y w : List Bool} {I : AnchoredInstance}
    (hs : stripWord y = false :: encAnchored I) (m : List Bool) :
    oracleReply (encProd encBits encBits (y, w)) m =
      encodeReply (modulus I.formula) (replyVals evalCircuitWord w y.length I.formula
        (I.start + I.len - msgLen m)
        (firstLen ((loopInput I.formula).tokens.drop (I.start + I.len - msgLen m)))
        (msgPt m)) := by
  have hdec : rawDecoder.decode (encAnchored I) = some I.rawOf := rawDecoder.decode_enc _
  simp only [oracleReply, oracleBody, undelimit_encProd, dropDelimited_encProd, encBits_apply, hs,
    List.tail_cons, withInstance, hdec, Option.elim_some, AnchoredInstance.rawOf_toInstance]

/-- Decoding the reply of the oracle prover gives its values. -/
private theorem decodeTyped_encodeReply (J : LoopInput) {vals : List ℕ}
    (hlt : ∀ a ∈ vals, a < J.modulus) (hlen : vals.length ≤ J.degree + 1) {B : ℕ}
    (hB : replyLimit J.modulus J.degree ≤ B) :
    decodeTyped J ((encodeReply J.modulus vals).take B) =
      ((List.range (J.degree + 1)).map fun i => vals.getD i 0).map Nat.cast := by
  unfold decodeTyped
  rw [List.take_take, Nat.min_eq_left hB, decodeReply_encodeReply hlt hlen]

end Semantics

/-! ### Semantics: the oracle prover agrees with the honest prover -/

section Agreement

open Cslib.Circuits Cslib.Circuits.Boolean

/-- **A reply that encodes the residues of the honest reply agrees with it.** The list `vals` of
residues below the modulus has at most `D + 1` entries and casts to the honest reply to a query
about `e` at `r`: encoded as a reply and read back by the machine, it agrees with the honest
reply. -/
private theorem agreesAt_decodeTyped_encodeReply (J : LoopInput) [NeZero J.modulus]
    {e : ArithQBF ℕ} {r : ℕ → ZMod J.modulus} {vals : List ℕ} {B : ℕ}
    (hB : replyLimit J.modulus J.degree ≤ B) (hlt : ∀ a ∈ vals, a < J.modulus)
    (hlen : vals.length ≤ J.degree + 1)
    (hvals : vals.map (Nat.cast : ℕ → ZMod J.modulus) = honestReplyAt J.degree e r) :
    AgreesAt J.degree (decodeTyped J ((encodeReply J.modulus vals).take B)) e r := by
  have hid : ∀ a ∈ vals, (ZMod.val ∘ (Nat.cast : ℕ → ZMod J.modulus)) a = id a := fun a ha => by
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a ha)]
  have hv : vals = (honestReplyAt J.degree e r).map ZMod.val := by
    rw [← hvals, List.map_map, List.map_congr_left hid, List.map_id]
  subst hv
  have hlen' : (honestReplyAt J.degree e r).length ≤ J.degree + 1 := by simpa using hlen
  rw [decodeTyped_encodeReply J hlt hlen hB]
  cases e with
  | bin o e₁ e₂ => exact ⟨getD_decoded _ _ hlen' 0, getD_decoded _ _ hlen' 1⟩
  | op o v e =>
    refine (List.take_of_length_le (by simp)).trans (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
    rw [← List.getD_eq_getElem _ _ h₁, getD_decoded _ _ hlen' i, honestReplyAt,
      List.getD_eq_getElem _ _ h₂]
  | _ => trivial

/-- **One step of the agreement, for a binary connective.** In the setting of a correct circuit,
the reply that encodes the values read from the circuit for the block of a binary connective at the
point `r`, read back by the machine, agrees with the honest reply: it gives the values of the two
arguments. -/
private theorem agreesAt_bin {w : List Bool} {k : ℕ} {I : AnchoredInstance} {e : ArithQBF ℕ}
    (hS : Setting w k I e) {B : ℕ}
    (hB : replyLimit I.toValue.input.modulus I.toValue.input.degree ≤ B)
    {o : ArithQBF.Connective} {e₁ e₂ : ArithQBF ℕ} {s : ℕ} {rest : List (ArithQBF.Kind × ℕ)}
    (hd : (loopInput I.formula).tokens.drop s = (ArithQBF.bin o e₁ e₂).tokens ++ rest)
    (hle : (ArithQBF.bin o e₁ e₂).tokens.length ≤ I.len)
    (r : ℕ → ZMod I.toValue.input.modulus) :
    AgreesAt I.toValue.input.degree (decodeTyped I.toValue.input
      ((encodeReply I.toValue.input.modulus (replyVals evalCircuitWord w k I.formula s
        (ArithQBF.bin o e₁ e₂).tokens.length (ptOf (loopInput I.formula).xs r))).take B))
      (ArithQBF.bin o e₁ e₂) r := by
  have hV := validFor_ptOf hS.valid.closed hd r
  have : NeZero I.toValue.input.modulus := ⟨hV.prime.ne_zero⟩
  have hD1 : 1 ≤ I.toValue.input.degree := one_le_degree _
  have hIf : (⟨I.formula, s, (ArithQBF.bin o e₁ e₂).tokens.length, [], 0⟩ :
      AnchoredInstance).IsFor (.bin o e₁ e₂) := ⟨rest, hd, rfl⟩
  have hh : headTok I.formula s = (connKind o, 0) := hIf.headTok_eq (tokens_bin o e₁ e₂)
  have hL : (⟨I.formula, s + 1, e₁.tokens.length, ptOf (loopInput I.formula).xs r, 0⟩ :
      AnchoredInstance).IsFor e₁ := hIf.bin_left _ 0
  have hR : (⟨I.formula, s + 1 + e₁.tokens.length, e₂.tokens.length,
      ptOf (loopInput I.formula).xs r, 0⟩ : AnchoredInstance).IsFor e₂ := hIf.bin_right _ 0
  have hll : leftLen I.formula s = e₁.tokens.length := hIf.leftLen_eq
  have hlen : (ArithQBF.bin o e₁ e₂).tokens.length = e₁.tokens.length + e₂.tokens.length + 1 := by
    rw [tokens_bin]
    simp
  have hl₂ : (ArithQBF.bin o e₁ e₂).tokens.length - 1 - e₁.tokens.length = e₂.tokens.length := by
    omega
  have hvars₁ : ∀ x ∈ e₁.vars, x ∈ (loopInput I.formula).xs :=
    fun x hx => hV.vars_mem x ((IsChild.bin_left o e₁ e₂).vars_subset x hx)
  have hvars₂ : ∀ x ∈ e₂.vars, x ∈ (loopInput I.formula).xs :=
    fun x hx => hV.vars_mem x ((IsChild.bin_right o e₁ e₂).vars_subset x hx)
  have hrv : replyVals evalCircuitWord w k I.formula s (ArithQBF.bin o e₁ e₂).tokens.length
      (ptOf (loopInput I.formula).xs r) = [e₁.eval r, e₂.eval r].map ZMod.val := by
    have hk : replyValsOf evalCircuitWord w k I.formula s (ArithQBF.bin o e₁ e₂).tokens.length
        (ptOf (loopInput I.formula).xs r) (connKind o) = binVals evalCircuitWord w k I.formula s
        (ArithQBF.bin o e₁ e₂).tokens.length (ptOf (loopInput I.formula).xs r) := by
      cases o <;> rfl
    unfold replyVals
    rw [hh]
    dsimp only
    rw [hk]
    unfold binVals
    rw [hll, hl₂]
    exact List.cons_eq_cons.2 ⟨hS.value_eq r hL (by omega) hvars₁,
      List.cons_eq_cons.2 ⟨hS.value_eq r hR (by omega) hvars₂, rfl⟩⟩
  rw [hrv]
  exact agreesAt_decodeTyped_encodeReply I.toValue.input hB
    (fun a ha => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact ZMod.val_lt b)
    (by simp; omega) (by simp [honestReplyAt])

/-- **One step of the agreement, for an operator.** In the setting of a correct circuit, the reply
that encodes the values read from the circuit for the block of an operator at the point `r`, read
back by the machine, agrees with the honest reply: it gives the coefficients of the polynomial of
its body in the variable of the operator. -/
private theorem agreesAt_op {w : List Bool} {k : ℕ} {I : AnchoredInstance} {e : ArithQBF ℕ}
    (hS : Setting w k I e) {B : ℕ}
    (hB : replyLimit I.toValue.input.modulus I.toValue.input.degree ≤ B)
    {o : ArithQBF.Operator} {v : ℕ} {e₁ : ArithQBF ℕ} {s : ℕ} {rest : List (ArithQBF.Kind × ℕ)}
    (hd : (loopInput I.formula).tokens.drop s = (ArithQBF.op o v e₁).tokens ++ rest)
    (hle : (ArithQBF.op o v e₁).tokens.length ≤ I.len)
    (r : ℕ → ZMod I.toValue.input.modulus) :
    AgreesAt I.toValue.input.degree (decodeTyped I.toValue.input
      ((encodeReply I.toValue.input.modulus (replyVals evalCircuitWord w k I.formula s
        (ArithQBF.op o v e₁).tokens.length (ptOf (loopInput I.formula).xs r))).take B))
      (ArithQBF.op o v e₁) r := by
  have hV := validFor_ptOf hS.valid.closed hd r
  have : Fact I.toValue.input.modulus.Prime := ⟨hV.prime⟩
  have : NeZero I.toValue.input.modulus := ⟨hV.prime.ne_zero⟩
  have hDlt : I.toValue.input.degree < I.toValue.input.modulus := hV.degree_lt
  have hmodP : modulus I.formula = I.toValue.input.modulus := (modulus_loopInput _).symm
  have hIf : (⟨I.formula, s, (ArithQBF.op o v e₁).tokens.length, [], 0⟩ :
      AnchoredInstance).IsFor (.op o v e₁) := ⟨rest, hd, rfl⟩
  have hf : ∀ pt : List ℕ, (⟨I.formula, s + 1, (ArithQBF.op o v e₁).tokens.length - 1, pt, 0⟩ :
      AnchoredInstance).IsFor e₁ := fun pt => hIf.op pt 0
  have hh : headTok I.formula s = (opKind o, v) := hIf.headTok_eq (tokens_op o v e₁)
  have hvars₁ : ∀ x ∈ e₁.vars, x ∈ (loopInput I.formula).xs :=
    fun x hx => hV.vars_mem x ((IsChild.op o v e₁).vars_subset x hx)
  have hDmax := hV.degree_ge
  rw [ArithQBF.maxRoundDegree, max_le_iff] at hDmax
  have hvals : ((List.range (I.toValue.input.degree + 1)).map fun z =>
      queryValue evalCircuitWord w k I.formula (s + 1) ((ArithQBF.op o v e₁).tokens.length - 1)
        (ValueInstance.setPoint ⟨loopInput I.formula, ptOf (loopInput I.formula).xs r, 0⟩ v z)) =
      (List.range (I.toValue.input.degree + 1)).map fun i : ℕ =>
        (((e₁.restrict r v).eval (i : ZMod I.toValue.input.modulus)).val) := by
    refine List.map_congr_left fun z hz => ?_
    have hzp : z < I.toValue.input.modulus := by
      have := List.mem_range.1 hz
      omega
    have key := hS.value_eq (Function.update r v (z : ZMod (loopInput I.formula).modulus))
      (hf _) (by omega) hvars₁
    rw [setPoint_ptOf ⟨loopInput I.formula, ptOf (loopInput I.formula).xs r, 0⟩ r rfl v z hzp]
    refine key.trans ?_
    rw [ArithQBF.eval_restrict]
    rfl
  have hrv : replyVals evalCircuitWord w k I.formula s (ArithQBF.op o v e₁).tokens.length
      (ptOf (loopInput I.formula).xs r) =
      interpMod I.toValue.input.modulus I.toValue.input.degree
        ((List.range (I.toValue.input.degree + 1)).map fun i : ℕ =>
          (((e₁.restrict r v).eval (i : ZMod I.toValue.input.modulus)).val)) := by
    have hk : replyValsOf evalCircuitWord w k I.formula s (ArithQBF.op o v e₁).tokens.length
        (ptOf (loopInput I.formula).xs r) (opKind o) = opVals evalCircuitWord w k I.formula s
        (ArithQBF.op o v e₁).tokens.length (ptOf (loopInput I.formula).xs r) := by
      cases o <;> rfl
    unfold replyVals
    rw [hh]
    dsimp only
    rw [hk]
    unfold opVals
    rw [hh]
    dsimp only
    rw [hmodP]
    exact congrArg (interpMod I.toValue.input.modulus I.toValue.input.degree) hvals
  rw [hrv]
  exact agreesAt_decodeTyped_encodeReply I.toValue.input hB
    (fun a ha => lt_of_mem_interpMod hV.prime.pos ha) (length_interpMod _ _ _).le
    (map_natCast_interpMod hDlt ((e₁.natDegree_restrict_le r v).trans hDmax.1))

/-- **The oracle prover agrees with the honest prover on the queries of the verifier.** In the
setting of a correct circuit with code `w`, the reply of the oracle prover to the message of a
query whose tokens are a suffix of the tokens of the block agrees with the honest reply. -/
private theorem agrees_oracle {y w : List Bool} {I : AnchoredInstance} {e : ArithQBF ℕ}
    (hS : Setting w y.length I e) (hstrip : stripWord y = false :: encAnchored I) {B : ℕ}
    (hB : replyLimit I.toValue.input.modulus I.toValue.input.degree ≤ B)
    (q : QueryAt (ZMod I.toValue.input.modulus)) (hq : q.formula.tokens ++ q.rest <:+ e.tokens) :
    AgreesAt I.toValue.input.degree (decodeTyped I.toValue.input
      ((oracleReply (encProd encBits encBits (y, w)) (queryMessage I.toValue.input q)).take B))
      q.formula q.point := by
  obtain ⟨e', rest', r'⟩ := q
  obtain ⟨rest₂, hd, hle⟩ := hS.block (e' := e') (rest := rest') hq
  have hmsg1 : msgLen (queryMessage I.toValue.input ⟨e', rest', r'⟩) =
      (e'.tokens ++ rest').length := msgLen_queryMessage _ _
  have hmsg2 : msgPt (queryMessage I.toValue.input ⟨e', rest', r'⟩) =
      ptOf (loopInput I.formula).xs r' := msgPt_queryMessage _ _
  have hmodP : modulus I.formula = I.toValue.input.modulus := (modulus_loopInput _).symm
  have hl' : firstLen ((loopInput I.formula).tokens.drop
      (I.start + I.len - (e'.tokens ++ rest').length)) = e'.tokens.length := by
    rw [hd, firstLen_tokens_append]
  have hle' : e'.tokens.length ≤ I.len := by
    rw [List.length_append] at hle
    omega
  rw [oracleReply_eq hstrip, hmsg1, hmsg2, hl', hmodP]
  cases e' with
  | bin o e₁ e₂ => exact agreesAt_bin hS hB hd hle' r'
  | op o v e₁ => exact agreesAt_op hS hB hd hle' r'
  | _ => trivial

end Agreement

/-! ### Completeness and soundness of the checker -/

section Checking

open Cslib.Circuits Cslib.Circuits.Boolean

/-- What remains after the leading `true`s of a word is empty or begins with `false`. -/
private theorem stripWord_eq_nil_or (y : List Bool) :
    stripWord y = [] ∨ ∃ u, stripWord y = false :: u := by
  induction y with
  | nil => exact Or.inl rfl
  | cons b t ih =>
    cases b with
    | false => exact Or.inr ⟨t, by simp [stripWord]⟩
    | true =>
      have : stripWord (true :: t) = stripWord t := by simp [stripWord]
      rwa [this]

/-- The word after the leading `true`s is shorter than the word. -/
private theorem length_stripWord_le (y : List Bool) : (stripWord y).length ≤ y.length :=
  List.length_dropWhile_le _ _

/-- Reading the instance of the word of an instance. -/
private theorem withInstance_encAnchored {δ : Type} (I : AnchoredInstance) (d : δ)
    (f : AnchoredInstance → δ) : withInstance (encAnchored I) d f = f I := by
  have hdec : rawDecoder.decode (encAnchored I) = some I.rawOf := rawDecoder.decode_enc _
  simp only [withInstance, hdec, Option.elim_some, AnchoredInstance.rawOf_toInstance]

/-- The checker accepts the words of `true`s. -/
private theorem chk_of_strip_nil {k : ℕ} {Control : Type}
    (M : Turing.MultiTapePTM k Bool Control Unit)
    (cc d : ℕ) {y w ρ : List Bool} (h : stripWord y = []) : chk M cc d ⟨y, w, ρ⟩ = true := by
  simp [chk, h]

/-- The checker on a word `false :: u` after the leading `true`s. -/
private theorem chk_of_strip_cons {k : ℕ} {Control : Type}
    (M : Turing.MultiTapePTM k Bool Control Unit)
    (cc d : ℕ) {y w ρ u : List Bool} (h : stripWord y = false :: u) :
    chk M cc d ⟨y, w, ρ⟩ = withInstance u false (chkOnInstance M cc d ⟨y, w, ρ⟩) := by
  simp [chk, h]

/-- The checks that do not involve the coins decide the verdict when they fail. -/
private theorem chkOnInstance_of_guard_false {k : ℕ} {Control : Type}
    (M : Turing.MultiTapePTM k Bool Control Unit) (cc d : ℕ) {x : ChkArgs} {I : AnchoredInstance}
    (h : chkGuard x I = false) : chkOnInstance M cc d x I = false := by
  simp [chkOnInstance, h]

/-- The checks that do not involve the coins leave the run when they pass. -/
private theorem chkOnInstance_of_guard_true {k : ℕ} {Control : Type}
    (M : Turing.MultiTapePTM k Bool Control Unit) (cc d : ℕ) {x : ChkArgs} {I : AnchoredInstance}
    (h : chkGuard x I = true) :
    chkOnInstance M cc d x I = runAccepts M (encProd encBits encBits (x.word, x.code))
      (encClaimInput (claimOf I.formula I.start I.len I.point (readValue x I)))
      (x.coins.take (coinCount cc d x I)) := by
  simp [chkOnInstance, h]

/-- The degree bound is at most the length of the encoded input of the machine. -/
private theorem degree_le_encClaimInput (J : ClaimInput) :
    J.input.degree ≤ (encClaimInput J).length := by
  refine le_trans ?_ (encClaimInput_input_length_le J)
  enc_len [encLoopInput_apply, encLoopInputFields, encParams_apply, encParamsFields]

/-- The modulus less one is at most the length of the encoded input of the machine. -/
private theorem modulusPred_le_encClaimInput (J : ClaimInput) :
    J.input.modulusPred ≤ (encClaimInput J).length := by
  refine le_trans ?_ (encClaimInput_input_length_le J)
  enc_len [encLoopInput_apply, encLoopInputFields, encParams_apply, encParamsFields]

/-- **The cap on the replies is above every honest reply.** -/
private theorem replyLimit_le (J : ClaimInput) :
    replyLimit J.input.modulus J.input.degree ≤ replyCap.eval (encClaimInput J).length := by
  have h1 := degree_le_encClaimInput J
  have h2 := modulusPred_le_encClaimInput J
  have hw : width J.input.modulus ≤ J.input.modulus := by
    unfold width
    have h3 : Nat.log 2 J.input.modulus < J.input.modulus :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (Nat.succ_ne_zero _)).2 Nat.lt_two_pow_self
    omega
  unfold replyLimit replyCap
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  calc (J.input.degree + 1) * width J.input.modulus
      ≤ ((encClaimInput J).length + 1) * ((encClaimInput J).length + 1) :=
        Nat.mul_le_mul (by omega)
          (hw.trans (by change J.input.modulusPred + 1 ≤ (encClaimInput J).length + 1; omega))
    _ = ((encClaimInput J).length + 1) ^ 2 := by ring

/-- The machine `M` with the clock `cc * (n + 1) ^ d` realizes the claim verifier: for every claim
it computes, as a program that makes oracle calls, the same distribution as the claim verifier. -/
private def Realizes {k : ℕ} {Control : Type} (M : Turing.MultiTapePTM k Bool Control Unit)
    (cc d : ℕ) : Prop :=
  ∀ (J : ClaimInput) (S : Type) (oracle : Unit × List Bool → StateT S PMF (List Bool)) (s : S),
    ProbOracleComp.runWith oracle (encBool <$> claimVerifier J) s =
      ProbOracleComp.runWith oracle
        (M.runOracle (cc * ((encClaimInput J).length + 1) ^ d) (encClaimInput J)) s

/-- **The oracle prover** of the advice `adv` on the input `x`: the prover that answers every
message by `oracleReply`, cut to `replyCap` bits. -/
private noncomputable def oracleProver (adv x : List Bool) : Prover Unit :=
  Prover.ofHistoryFun fun h q => (oracleG (adv, (h, q))).take (replyCap.eval x.length)

variable {k : ℕ} {Control : Type} [Finite Control] (M : Turing.MultiTapePTM k Bool Control Unit)
  (cc d : ℕ)

omit [Finite Control] in
/-- **Acceptance against the oracle prover is a count of coin strings.** -/
private theorem acceptProb_oracleProver (hM : Realizes M cc d) (J : ClaimInput) (adv : List Bool) :
    acceptProb (claimVerifier J) (oracleProver adv (encClaimInput J)) =
      ((Finset.univ.filter fun r : Fin (cc * ((encClaimInput J).length + 1) ^ d) → Bool =>
        runAccepts M adv (encClaimInput J) (List.ofFn r) = true).card : ENNReal) /
        (2 ^ (cc * ((encClaimInput J).length + 1) ^ d) : ℕ) := by
  have h := Interaction.acceptProb_ofHistoryFun M (fun S oracle s => hM J S oracle s)
    (fun h q => (oracleG (adv, (h, q))).take (replyCap.eval (encClaimInput J).length))
  unfold oracleProver
  rw [h]
  simp only [runAccepts, Interaction.directRun, decide_eq_true_eq]
  rfl

omit [Finite Control] in
/-- **A run against the oracle prover on a claim that the verifier accepts with certainty accepts
on every coin string** of the length of the clock. -/
private theorem runAccepts_of_acceptProb_eq_one (hM : Realizes M cc d) {J : ClaimInput}
    {adv : List Bool}
    (h : acceptProb (claimVerifier J) (oracleProver adv (encClaimInput J)) = 1) {ρ : List Bool}
    (hρ : ρ.length = cc * ((encClaimInput J).length + 1) ^ d) :
    runAccepts M adv (encClaimInput J) ρ = true := by
  rw [acceptProb_oracleProver M cc d hM] at h
  have hcard := Nat.cast_inj.1 ((ENNReal.div_eq_one_iff
    (Nat.cast_ne_zero.2 (by positivity)) (ENNReal.natCast_ne_top _)).1 h)
  have hall := Finset.card_filter_eq_iff.1 (hcard.trans (by
    rw [Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]))
  obtain ⟨r, hr⟩ : ∃ r : Fin (cc * ((encClaimInput J).length + 1) ^ d) → Bool,
      List.ofFn r = ρ := ⟨BitString.ofList _ _, BitString.ofFn_ofList hρ⟩
  rw [← hr]
  exact hall r (Finset.mem_univ r)

/-- **Soundness against every prover** of the oracle verifier, on a false claim. -/
private theorem accept_le {I : AnchoredInstance} {e : ArithQBF ℕ} (hI : I.Valid) (hf : I.IsFor e)
    (hsub : IsSub e (arithOf I.formula)) {v : ℕ} (hv : v < modulus I.formula)
    (hne : v ≠ (I.toValue.value e).val) (P : Prover Unit) :
    acceptProb (claimVerifier (claimOf I.formula I.start I.len I.point v)) P ≤ 1 / 3 := by
  have hV := hI.validFor hsub hf
  have hm : I.toValue.input.modulus = modulus I.formula := modulus_loopInput _
  have hcval : ((v : ZMod I.toValue.input.modulus)).val = v := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hm ▸ hv)]
  have hc : e.eval I.toValue.pointFun ≠ (v : ZMod I.toValue.input.modulus) := by
    intro h
    apply hne
    have := congrArg ZMod.val h
    rw [hcval] at this
    exact this.symm
  have key := acceptProb_claimVerifier_le I.toValue.input hV.prime e hV.tokens_eq
    (by have := hV.ops_le; omega) hV.degree_ge hV.vars_mem I.toValue.pointFun
    (v : ZMod I.toValue.input.modulus) hc P
  rw [hcval] at key
  rw [claimOf_eq]
  exact key

/-- The verifier accepts a true claim read from a correct circuit with probability one. -/
private theorem acceptProb_oracleProver_eq_one {y w : List Bool} {I : AnchoredInstance}
    {e : ArithQBF ℕ}
    (hS : Setting w y.length I e) (hsub : IsSub e (arithOf I.formula))
    (hstrip : stripWord y = false :: encAnchored I) :
    acceptProb (claimVerifier (claimOf I.formula I.start I.len I.point
      (I.toValue.value e).val))
      (oracleProver (encProd encBits encBits (y, w)) (encClaimInput (claimOf I.formula I.start
        I.len I.point (I.toValue.value e).val))) = 1 := by
  have hV := hS.valid.validFor hsub hS.isFor
  rw [claimOf_eq]
  have hB : replyLimit I.toValue.input.modulus I.toValue.input.degree ≤
      replyCap.eval (encClaimInput ⟨I.toValue.input,
        ⟨canonPt I.toValue.input.xs I.toValue.pointFun, (I.toValue.value e).val⟩⟩).length := by
    rw [← claimOf_eq]
    exact replyLimit_le (claimOf I.formula I.start I.len I.point (I.toValue.value e).val)
  exact acceptProb_claimVerifier_eq_one_of_suffix I.toValue.input e hV.tokens_eq hV.degree_ge
    hV.vars_mem I.toValue.pointFun (I.toValue.value e) rfl
    (fun m => (oracleReply (encProd encBits encBits (y, w)) m).take (replyCap.eval
      (encClaimInput ⟨I.toValue.input,
        ⟨canonPt I.toValue.input.xs I.toValue.pointFun, (I.toValue.value e).val⟩⟩).length))
    (fun q hq => agrees_oracle hS hstrip hB q hq)

end Checking

/-! ### The main theorems about the checker -/

section Final

open Cslib.Circuits Cslib.Circuits.Boolean

variable {k : ℕ} {Control : Type} [Finite Control] (M : Turing.MultiTapePTM k Bool Control Unit)
  (cc d : ℕ)

/-- The number of coins `t` of a run of the checker on `y` and the circuit code `w`: none, or the
number of coins of the run on the claim of the valid instance that `y` encodes. -/
private def IsCoinCount (y w : List Bool) (t : ℕ) : Prop :=
  t = 0 ∨ ∃ I : AnchoredInstance, I.Valid ∧ encAnchored I = (stripWord y).tail ∧
    t = coinCount cc d ⟨y, w, []⟩ I

omit [Finite Control] in
/-- **Soundness of the checker.** On a word outside the anchored language and any code `w`, there
are a number of coins `t` and a verdict `P` on `t` coins such that the checker, on every longer
coin string, answers `P` of its first `t` coins, and `P` accepts at most a third of the coin
strings of length `t`. -/
private theorem chk_sound (hM : Realizes M cc d) {y : List Bool} (hy : y ∉ anchoredLanguage)
    (w : List Bool) :
    ∃ (t : ℕ) (P : List Bool → Bool), IsCoinCount cc d y w t ∧
      (∀ ρ : List Bool, t ≤ ρ.length → chk M cc d ⟨y, w, ρ⟩ = P (ρ.take t)) ∧
      3 * (Finset.univ.filter fun r : Fin t → Bool => P (List.ofFn r) = true).card ≤ 2 ^ t := by
  have hrej : (∀ ρ, chk M cc d ⟨y, w, ρ⟩ = false) → ∃ (t : ℕ) (P : List Bool → Bool),
      IsCoinCount cc d y w t ∧
      (∀ ρ : List Bool, t ≤ ρ.length → chk M cc d ⟨y, w, ρ⟩ = P (ρ.take t)) ∧
      3 * (Finset.univ.filter fun r : Fin t → Bool => P (List.ofFn r) = true).card ≤ 2 ^ t :=
    fun h => ⟨0, fun _ => false, Or.inl rfl, fun ρ _ => h ρ, by simp⟩
  rcases stripWord_eq_nil_or y with hs | ⟨u, hs⟩
  · exact absurd (show y ∈ anchoredLanguage from Or.inl hs) hy
  · have hu : u ∉ anchoredBase := fun hu =>
      hy (show y ∈ anchoredLanguage from Or.inr ⟨u, hu, hs⟩)
    cases hdec : rawDecoder.decode u with
    | none =>
      refine hrej fun ρ => ?_
      rw [chk_of_strip_cons M cc d hs]
      simp [withInstance, hdec]
    | some r =>
      have hchk : ∀ ρ, chk M cc d ⟨y, w, ρ⟩ = chkOnInstance M cc d ⟨y, w, ρ⟩ r.toInstance :=
        fun ρ => by
          rw [chk_of_strip_cons M cc d hs]
          simp [withInstance, hdec]
      generalize r.toInstance = I at hchk
      by_cases hfirst : chkGuard ⟨y, w, []⟩ I = true
      · have hfirst' := hfirst
        unfold chkGuard at hfirst'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfirst'
        obtain ⟨⟨hvalid, henc⟩, hbit⟩ := hfirst'
        have hI : I.Valid := validB_iff.1 hvalid
        have henc' : encAnchored I = u := by simpa [hs] using henc
        have hnb : ¬ I.BitSet := fun h =>
          hu (henc' ▸ (encAnchored_mem_anchoredBase hI).2 h)
        obtain ⟨e, hsub, hf⟩ := hI.exists_isFor
        have hne : readValue ⟨y, w, []⟩ I ≠
            (I.toValue.value e).val := by
          intro hv
          apply hnb
          refine (AnchoredInstance.BitSet_iff hf).2 ?_
          rw [← hv]
          exact hbit
        have hlt : readValue ⟨y, w, []⟩ I <
            modulus I.formula := queryValue_lt _ _ _ _ _ _ _
        have hle := accept_le hI hf hsub hlt hne
          (oracleProver (encProd encBits encBits (y, w)) (encClaimInput (claimOf I.formula
            I.start I.len I.point (readValue ⟨y, w, []⟩ I))))
        have hcount := acceptProb_oracleProver M cc d hM (claimOf I.formula I.start I.len I.point
          (readValue ⟨y, w, []⟩ I))
          (encProd encBits encBits (y, w))
        rw [hcount] at hle
        refine ⟨coinCount cc d ⟨y, w, []⟩ I,
          fun r => runAccepts M (encProd encBits encBits (y, w)) (encClaimInput (claimOf I.formula
            I.start I.len I.point (readValue ⟨y, w, []⟩ I))) r,
          Or.inr ⟨I, hI, by rw [hs]; exact henc', rfl⟩, ?_, ?_⟩
        · intro ρ _
          rw [hchk, chkOnInstance_of_guard_true M cc d (x := ⟨y, w, ρ⟩) hfirst]
          rfl
        · exact three_mul_le_of_div_le (by positivity) hle
      · refine hrej fun ρ => ?_
        rw [hchk]
        exact chkOnInstance_of_guard_false M cc d (x := ⟨y, w, ρ⟩) (Bool.eq_false_iff.2 hfirst)

omit [Finite Control] in
/-- **Perfect completeness of the checker.** On a word of the anchored language and the code of
a circuit that decides the anchored language at its length, there is a number of coins `t` such
that the checker accepts on every coin string of at least `t` coins. -/
private theorem chk_complete (hM : Realizes M cc d) {y : List Bool} (hy : y ∈ anchoredLanguage)
    {C : Circuit signature y.length 1}
    (hC : C.Computes interpretation (single (anchoredLanguage.slice y.length))) :
    ∃ t, IsCoinCount cc d y (evalPrefix C) t ∧
      ∀ ρ : List Bool, t ≤ ρ.length → chk M cc d ⟨y, evalPrefix C, ρ⟩ = true := by
  rcases (hy : stripWord y = [] ∨ ∃ u ∈ anchoredBase, stripWord y = false :: u) with
    hs | ⟨u, hu, hs⟩
  · exact ⟨0, Or.inl rfl, fun ρ _ => chk_of_strip_nil M cc d hs⟩
  · obtain ⟨I, hI, hIu, hbit⟩ := hu
    obtain ⟨e, hsub, hf⟩ := hI.exists_isFor
    have hstrip : stripWord y = false :: encAnchored I := by rw [hs, hIu]
    have hsmall : (encAnchored I).length < y.length := by
      have h1 := length_stripWord_le y
      rw [hs] at h1
      simp only [List.length_cons] at h1
      rw [hIu]
      omega
    have hD : ∀ w : List Bool, w.length = y.length →
        (evalCircuitWord (evalPrefix C ++ w) = true ↔ w ∈ anchoredLanguage) :=
      fun w hw => eval_evalPrefix_iff C hC hw
    have hS : Setting (evalPrefix C) y.length I e := ⟨hI, hf, hD, hsmall⟩
    have hv : ∀ ρ : List Bool, readValue ⟨y, evalPrefix C, ρ⟩ I = (I.toValue.value e).val := by
      intro ρ
      have hk : anchoredLength I.formula I.len < y.length := by
        rw [← length_encAnchored hI]
        exact hsmall
      exact queryValue_eq_value hD hf hI.closed hI.point_length hI.point_lt hk
    have hfirst : ∀ ρ : List Bool, chkGuard ⟨y, evalPrefix C, ρ⟩ I = true := by
      intro ρ
      unfold chkGuard
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨validB_iff.2 hI, ?_⟩, ?_⟩
      · rw [hs]
        exact hIu
      · rw [hv]
        exact (AnchoredInstance.BitSet_iff hf).1 hbit
    have hone := acceptProb_oracleProver_eq_one hS hsub hstrip
    refine ⟨coinCount cc d ⟨y, evalPrefix C, []⟩ I,
      Or.inr ⟨I, hI, by rw [hs]; exact hIu, rfl⟩, fun ρ hρ => ?_⟩
    rw [chk_of_strip_cons M cc d hs, ← hIu, withInstance_encAnchored,
      chkOnInstance_of_guard_true M cc d (hfirst ρ)]
    change runAccepts M (encProd encBits encBits (y, evalPrefix C))
      (encClaimInput (claimOf I.formula I.start I.len I.point
        (readValue ⟨y, evalPrefix C, ρ⟩ I)))
      (ρ.take (coinCount cc d ⟨y, evalPrefix C, ρ⟩ I)) = true
    rw [hv]
    refine runAccepts_of_acceptProb_eq_one M cc d hM hone ?_
    rw [List.length_take, Nat.min_eq_left
      (show coinCount cc d ⟨y, evalPrefix C, ρ⟩ I ≤ ρ.length from hρ)]
    unfold coinCount
    rw [hv]

/-- The claim of the zero value on the instance of a word, or a fixed claim: its length bounds the
number of coins. -/
private noncomputable def claimZero (y : List Bool) : ClaimInput :=
  withInstance (stripWord y).tail (claimOf QBF.top 0 0 [] 0) fun I =>
    claimOf I.formula I.start I.len I.point 0

/-- The claim of the zero value is computable in polynomial time. -/
private theorem computableInPolyTime_claimZero :
    ComputableInPolyTime claimZero encBits encClaimInput :=
  computableInPolyTime_withInstance (f := fun _ I => claimOf I.formula I.start I.len I.point 0)
    (ComputableInPolyTime.bitsTail.comp (computableInPolyTime_stripWord .id')) (.const _)
    (computableInPolyTime_claimOf (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime))

/-- The length of the word of a claim grows by the value. -/
private theorem length_encClaimInput_value (L : LoopInput) (p : List (ℕ × ℕ)) (v : ℕ) :
    (encClaimInput ⟨L, ⟨p, v⟩⟩).length = (encClaimInput ⟨L, ⟨p, 0⟩⟩).length + v := by
  enc_len [encClaimInput_apply, encClaimInputFields, encClaim_apply, encClaimFields]

/-- A value below the modulus at most doubles the length of the word of the claim. -/
private theorem length_claimOf_le (ψ : QBF ℕ) (s l : ℕ) (pt : List ℕ) {v : ℕ} (hv : v < modulus ψ) :
    (encClaimInput (claimOf ψ s l pt v)).length ≤
      2 * (encClaimInput (claimOf ψ s l pt 0)).length := by
  have h := length_encClaimInput_value (claimOf ψ s l pt 0).input
    (claimOf ψ s l pt 0).claim.point v
  have hm := modulusPred_le_encClaimInput (claimOf ψ s l pt 0)
  have hmod : (claimOf ψ s l pt 0).input.modulusPred = modulus ψ - 1 := rfl
  have e1 : claimOf ψ s l pt v =
      ⟨(claimOf ψ s l pt 0).input, ⟨(claimOf ψ s l pt 0).claim.point, v⟩⟩ := rfl
  have e2 : claimOf ψ s l pt 0 =
      ⟨(claimOf ψ s l pt 0).input, ⟨(claimOf ψ s l pt 0).claim.point, 0⟩⟩ := rfl
  rw [e1, h, ← e2]
  omega

/-- **The number of coins is polynomial in the length of the word.** -/
private theorem exists_coin_bound :
    ∃ q : Polynomial ℕ,
      ∀ (y w : List Bool) (t : ℕ), IsCoinCount cc d y w t → t ≤ q.eval y.length := by
  obtain ⟨P, hP⟩ := ComputableInPolyTime.exists_polynomial_eval_length_le
    computableInPolyTime_claimZero (Polynomial.C cc * (2 * Polynomial.X + 1) ^ d)
  refine ⟨P, fun y w t ht => ?_⟩
  rcases ht with rfl | ⟨I, hI, hIu, rfl⟩
  · exact Nat.zero_le _
  · have h0 := hP y
    have hz : claimZero y = claimOf I.formula I.start I.len I.point 0 := by
      unfold claimZero
      rw [← hIu, withInstance_encAnchored]
    rw [hz] at h0
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at h0
    have h0' : cc * (2 * (encClaimInput (claimOf I.formula I.start I.len I.point 0)).length +
        1) ^ d ≤ P.eval y.length := h0
    refine le_trans ?_ h0'
    unfold coinCount readValue
    dsimp only
    have hv := queryValue_lt evalCircuitWord w y.length I.formula I.start I.len I.point
    have hl := length_claimOf_le I.formula I.start I.len I.point hv
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Final

/-! ### A checker with a fixed number of coins -/

open Cslib.Circuits Cslib.Circuits.Boolean Finset

/-- **A same-length checker for the anchored language**: the checker property of the language of
[MurrayWilliams2018], Theorem 2.2, that their Theorem 3.1 uses, in circuit form. There are a
polynomial `q` and a polynomial-time `chk`, reading a word `y`, a word `w` in place of a circuit
code and `q.eval |y|` coins, such that: if `y` is in the anchored language and `w` is the code of a
De Morgan circuit that decides the anchored language at the length of `y`, then `chk` accepts on
every coin string; and if `y` is not in the language, then for every `w` it accepts on at most a
third of the coin strings. `PSPACE` membership, which Theorem 2.2 also states, is not proved
(open under #889). -/
theorem exists_checker_anchoredLanguage :
    ∃ (q : Polynomial ℕ) (chk : List Bool × List Bool × List Bool → Bool),
      ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool ∧
      (∀ (y : List Bool) (C : Circuit signature y.length 1),
        C.Computes interpretation (single (anchoredLanguage.slice y.length)) →
        y ∈ anchoredLanguage →
        ∀ ρ : BitString (q.eval y.length), chk (y, evalPrefix C, List.ofFn ρ) = true) ∧
      (∀ y, y ∉ anchoredLanguage → ∀ w : List Bool,
        3 * #{ρ : BitString (q.eval y.length) | chk (y, w, List.ofFn ρ) = true} ≤
          2 ^ q.eval y.length) := by
  obtain ⟨k, Control, hfin, M, cc, d, hreal⟩ := isOraclePPTOn_claimVerifier.exists_halting_polyClock
  have hM : Realizes M cc d := fun J S oracle s => by
    simpa only [ProbOracleComp.runWith_map] using (hreal J S oracle s).1
  obtain ⟨q, hq⟩ := exists_coin_bound cc d
  refine ⟨q, fun p => chk M cc d ⟨p.1, p.2.1, p.2.2⟩,
    (computableInPolyTime_chk M cc d).comp (by polytime), fun y C hC hy ρ => ?_, fun y hy w => ?_⟩
  · obtain ⟨t, hok, hall⟩ := chk_complete M cc d hM hy hC
    exact hall _ (by rw [List.length_ofFn]; exact hq y _ t hok)
  · obtain ⟨t, P, hok, hchk, hcard⟩ := chk_sound M cc d hM hy w
    have htN : t ≤ q.eval y.length := hq y w t hok
    have hfilter : #{ρ : BitString (q.eval y.length) | chk M cc d ⟨y, w, List.ofFn ρ⟩ = true} =
        #{ρ : BitString (q.eval y.length) | P ((List.ofFn ρ).take t) = true} := by
      refine congrArg Finset.card (Finset.filter_congr fun ρ _ => ?_)
      rw [hchk _ (by rw [List.length_ofFn]; exact htN)]
    rw [hfilter, Cslib.BitString.card_filter_take htN (fun l => P l = true)]
    calc 3 * (2 ^ (q.eval y.length - t) * #{ρ : BitString t | P (List.ofFn ρ) = true})
        = 2 ^ (q.eval y.length - t) * (3 * #{ρ : BitString t | P (List.ofFn ρ) = true}) := by
          ring
      _ ≤ 2 ^ (q.eval y.length - t) * 2 ^ t := Nat.mul_le_mul_left _ hcard
      _ = 2 ^ q.eval y.length := by rw [← pow_add, Nat.sub_add_cancel htN]

end Cslib.Complexity.QBFProtocol
