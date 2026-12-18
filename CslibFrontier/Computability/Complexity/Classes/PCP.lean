/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
# The classes PCP(r, q)

A probabilistically checkable proof system for a problem `A` [Arora and Safra][AroraSafra1998],
[Arora and Barak, Chapter 11][AroraBarak09] is a verifier that, on an instance `a`, reads a random
string `ρ`, computes from `a` and `ρ` a list of positions in a proof `π`, reads the bits of `π` at
those positions, and accepts or rejects. Every member of `A` has a proof that is accepted for every
random string (completeness), and for a non-member every proof is rejected for at least half of the
random strings (soundness).

## Non-adaptivity

A verifier (`PCPVerifier`) consists of three functions: the number of random bits it uses on an
instance, the positions it queries, and its verdict on a `PCPVerdictInput` holding the instance,
the random string, and the proof bits read. It is **non-adaptive**, as in Arora and Barak: all
queried positions depend only on the instance and the random string, never on earlier proof bits.
A proof is a finite string, and a position past its end reads as `false`.

For the **adaptive** counterpart, where each query position may depend on previously read proof
bits, see `Cslib.Complexity.AdaptivePCPVerifier` and `Cslib.Complexity.AdaptivePCP` in
`CslibFrontier/Computability/Complexity/Classes/PCP/Adaptive.lean` (which proves the
`O(log n)`-query non-adaptive simulation
`Cslib.Complexity.exists_mem_PCP_two_pow_sub_one_of_mem_AdaptivePCP`, the constant-query
equivalence `Cslib.Complexity.AdaptivePCP_const_eq_PCP`, and embeds `AdaptivePCP` into
`Cslib.Complexity.PCPPoly` via `Cslib.Complexity.AdaptivePCP_subset_PCPPoly`), and
`Cslib.Complexity.PCPPoly` in `CslibFrontier/Computability/Complexity/Classes/PCP/Oracle.lean` for
the adaptive proof-oracle model.

## Efficiency and resource bounds

The verifier is polynomial-time (`PCPVerifier.PolyTime`) when all three functions are computable
in polynomial time, with the number of random bits in unary, queried positions in binary, and the
verdict taking `PCPVerdictInput α` under `encPCPVerdictInput enc` (preserving the left-nested
`encProd (encProd enc encBits) encBits` word layout). Encoding the coin count in unary enforces
that a polynomial-time verifier can toss at most `poly(|enc a|)` coins even when `r` is
superpolynomial, so `queries` and `verdict` (whose time is measured in the length of `(a, ρ)` and
the bits read) always run in time polynomial in the length of the encoded instance.

`PCP r q enc` follows Arora and Barak in allowing multiplicative constant factors: a problem is in
it when, for some constants `c` and `d`, a polynomial-time verifier uses at most `c * r n` random
bits and at most `d * q n` queries on instances whose encoding has length `n`. The verifier computes
the number of random bits it uses itself, and `r` only bounds it. (If the verifier were handed
exactly `c * r n` random bits, an uncomputable `r` could smuggle information into the length of
the random string and put undecidable problems into the class.)

Using `c * r n` and `d * q n` (without an additive constant) intentionally preserves exact
zero-coin (`PCP(0, q)`) and zero-query (`PCP(r, 0)`) semantics. At the individual-verifier level,
`r = Nat.log 2` vanishes at `n = 0, 1`, forcing any verifier with bound `c * Nat.log 2 n` to use
zero coins on instances of encoded length at most `1`; concrete verifier constructions (such as
`PCPVerifier.isPolyTime_queryTable`) and the standard class-level theorems (`PCP_log_subset_NP`,
`NP_eq_PCP_log`, `PCP_zero_log`) therefore write `fun n => Nat.log 2 n + 1`. At the class level,
finitely many short instances can be decided directly with zero coins and zero queries, so
`PCP (Nat.log 2) q enc = PCP (fun n => Nat.log 2 n + 1) q enc` and
`PCP r (Nat.log 2) enc = PCP r (fun n => Nat.log 2 n + 1) enc` (see
`CslibFrontier/Computability/Complexity/Classes/PCP/Robustness.lean`).

The PCP theorem, `NP = PCP(log n, 1)`, is proved as `Cslib.Complexity.NP_eq_PCP_log` in
`Computability/PCP/Completeness`, whose module documentation outlines the proof and names its
stages in `Cslib.PCP`.

## Main definitions

* `Cslib.Complexity.PCPVerdictInput`, with left-nested encoding `encPCPVerdictInput`.
* `Cslib.Complexity.PCPVerifier`, with `PCPVerifier.answers`, `PCPVerifier.accepts`,
  `PCPVerifier.acceptCount`, and `PCPVerifier.PolyTime`.
* `Cslib.Complexity.IsPCPVerifier`: the bounds on random bits and queries, completeness and
  soundness.
* `Cslib.Complexity.PCP`.

## Main results

* `Cslib.Complexity.PCP_mono_randomness`, `Cslib.Complexity.PCP_mono_queries`: more randomness or
  more queries give a larger class.

## References

* [S. Arora, S. Safra, *Probabilistic checking of proofs*][AroraSafra1998]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Input to a PCP verifier's verdict function: the problem instance, the verifier's random
string, and the proof bits read at the queried positions. -/
@[ext]
structure PCPVerdictInput (α : Type*) where
  /-- The problem instance. -/
  input : α
  /-- The verifier's random string. -/
  random : List Bool
  /-- The proof bits read at the queried positions. -/
  answers : List Bool

section VerdictEncoding

/-- The encoding of a PCP verdict input: the framed `(input, random)` pair (with framed `input`,
then `random`), followed by `answers`, matching the left-nested tuple encoding
`encProd (encProd enc encBits) encBits`. -/
def encPCPVerdictInput {α : Type*} (enc : α ↪ List Bool) : PCPVerdictInput α ↪ List Bool :=
  encOfEquiv
    ⟨fun x => ((x.input, x.random), x.answers),
     fun ((a, ρ), ans) => ⟨a, ρ, ans⟩,
     fun _ => rfl, fun _ => rfl⟩
    (encProd (encProd enc encBits) encBits)

/-- Unfolding `encPCPVerdictInput` to the left-nested tuple encoding. -/
@[simp]
theorem encPCPVerdictInput_apply {α : Type*} (enc : α ↪ List Bool) (x : PCPVerdictInput α) :
    encPCPVerdictInput enc x =
      encProd (encProd enc encBits) encBits ((x.input, x.random), x.answers) :=
  rfl

-- `ComputableInPolyTime.prod` (and the underlying degree/big-O product combinators) require paired
-- components to share universe `Type`, keeping polynomial-time encoding rules in `Type`.
variable {α γ : Type} {encIn : γ ↪ List Bool}

/-- Reading the instance field of a polynomial-time PCP verdict input is polynomial-time. -/
@[scoped fun_prop]
theorem encPCPVerdictInput_input_polyTime (enc : α ↪ List Bool) {g : γ → PCPVerdictInput α}
    (h : ComputableInPolyTime g encIn (encPCPVerdictInput enc)) :
    ComputableInPolyTime (fun a => (g a).input) encIn enc :=
  (h.of_enc_eq (g := fun a => (((g a).input, (g a).random), (g a).answers)) fun _ => rfl).fst'.fst'

/-- Reading the random-string field of a polynomial-time PCP verdict input is polynomial-time. -/
@[scoped fun_prop]
theorem encPCPVerdictInput_random_polyTime (enc : α ↪ List Bool) {g : γ → PCPVerdictInput α}
    (h : ComputableInPolyTime g encIn (encPCPVerdictInput enc)) :
    ComputableInPolyTime (fun a => (g a).random) encIn encBits :=
  (h.of_enc_eq (g := fun a => (((g a).input, (g a).random), (g a).answers)) fun _ => rfl).fst'.snd'

/-- Reading the answers field of a polynomial-time PCP verdict input is polynomial-time. -/
@[scoped fun_prop]
theorem encPCPVerdictInput_answers_polyTime (enc : α ↪ List Bool) {g : γ → PCPVerdictInput α}
    (h : ComputableInPolyTime g encIn (encPCPVerdictInput enc)) :
    ComputableInPolyTime (fun a => (g a).answers) encIn encBits :=
  (h.of_enc_eq (g := fun a => (((g a).input, (g a).random), (g a).answers)) fun _ => rfl).snd'

/-- Constructing a PCP verdict input from polynomial-time components is polynomial-time. -/
@[scoped fun_prop]
theorem encPCPVerdictInput_mk_polyTime (enc : α ↪ List Bool)
    {input : γ → α} {random answers : γ → List Bool}
    (hinput : ComputableInPolyTime input encIn enc)
    (hrandom : ComputableInPolyTime random encIn encBits)
    (hanswers : ComputableInPolyTime answers encIn encBits) :
    ComputableInPolyTime (fun a => (⟨input a, random a, answers a⟩ : PCPVerdictInput α))
      encIn (encPCPVerdictInput enc) :=
  ((hinput.prod hrandom).prod hanswers).of_enc_eq fun _ => rfl

end VerdictEncoding

/-- A non-adaptive verifier of probabilistically checkable proofs for instances of type `α`: all
queried positions are computed from the instance and the random string before any proof bits are
read. -/
structure PCPVerifier (α : Type*) where
  /-- The number of random bits used on an instance. -/
  coins : α → ℕ
  /-- The positions of the proof read on an instance and a random string. -/
  queries : α × List Bool → List ℕ
  /-- The verdict on an instance, a random string, and the bits read at the queried positions. -/
  verdict : PCPVerdictInput α → Bool

namespace PCPVerifier

section Semantics

variable {α : Type*}

/-- The bits of the proof `π` at the positions `is`; a position past the end of `π` reads as
`false`. -/
def answers (π : List Bool) (is : List ℕ) : List Bool := is.map fun i => π.getD i false

/-- Reading no positions returns the empty answer list. -/
@[simp, scoped grind =]
theorem answers_nil (π : List Bool) : answers π [] = [] := rfl

/-- Reading a cons of positions reads the head position followed by the tail positions. -/
@[simp, scoped grind =]
theorem answers_cons (π : List Bool) (i : ℕ) (is : List ℕ) :
    answers π (i :: is) = π.getD i false :: answers π is := rfl

/-- Reading concatenated position lists concatenates their answer lists. -/
@[simp, scoped grind =]
theorem answers_append (π : List Bool) (is js : List ℕ) :
    answers π (is ++ js) = answers π is ++ answers π js :=
  List.map_append

/-- The number of bits read equals the number of queried positions. -/
@[simp, scoped grind =]
theorem length_answers (π : List Bool) (is : List ℕ) : (answers π is).length = is.length :=
  List.length_map _

/-- Looking up an in-bounds entry of `answers π is` returns the bit of `π` at the corresponding
queried position. -/
@[scoped grind =]
theorem getD_answers (π : List Bool) (is : List ℕ) {j : ℕ} (hj : j < is.length) :
    (answers π is).getD j false = π.getD is[j] false := by
  simp [answers, List.getD_eq_getElem?_getD, hj]

/-- Reading every position of a proof below its length recovers the proof. -/
@[simp, scoped grind =]
theorem answers_range_length (π : List Bool) : answers π (List.range π.length) = π := by
  apply List.ext_getElem (by simp [answers])
  intro i _ h
  simp [answers, List.getElem?_eq_getElem h]

/-- The verdict of `V` on the instance `a` with the proof `π` and the random string `ρ`. -/
def accepts (V : PCPVerifier α) (a : α) (π ρ : List Bool) : Bool :=
  V.verdict ⟨a, ρ, answers π (V.queries (a, ρ))⟩

/-- The number of random strings of length `V.coins a` on which `V` accepts `(a, π)`.
Instantiates `Cslib.Complexity.acceptCount` at `Unit` so `PCPVerifier.acceptCount` is universe
polymorphic in `α : Type*` while staying definitionally equal to `Cslib.Complexity.acceptCount`
at `Type`. -/
def acceptCount (V : PCPVerifier α) (a : α) (π : List Bool) : ℕ :=
  Cslib.Complexity.acceptCount (fun p : Unit × List Bool => V.accepts a π p.2) () (V.coins a)

/-- Two verifiers with the same coin count and acceptance predicate on `(a, π)` have the same
acceptance count. -/
theorem acceptCount_congr {V W : PCPVerifier α} {a : α} {π : List Bool}
    (hcoins : V.coins a = W.coins a)
    (hacc : ∀ ρ : List Bool, ρ.length = V.coins a → V.accepts a π ρ = W.accepts a π ρ) :
    V.acceptCount a π = W.acceptCount a π := by
  unfold acceptCount Cslib.Complexity.acceptCount
  generalize hc : V.coins a = n at hcoins hacc ⊢
  rw [← hcoins]
  congr 1
  ext ρ
  simp [hacc (List.ofFn ρ) List.length_ofFn]

/-- At most all `2 ^ V.coins a` random strings are accepted. -/
theorem acceptCount_le_two_pow (V : PCPVerifier α) (a : α) (π : List Bool) :
    V.acceptCount a π ≤ 2 ^ V.coins a :=
  Cslib.Complexity.acceptCount_le_two_pow

scoped grind_pattern acceptCount_le_two_pow => V.acceptCount a π

/-- With zero random bits, `V.acceptCount` is `1` if `V` accepts on `[]` and `0` otherwise. -/
theorem acceptCount_of_coins_eq_zero {V : PCPVerifier α} {a : α} (h : V.coins a = 0)
    (π : List Bool) :
    V.acceptCount a π = if V.accepts a π [] = true then 1 else 0 := by
  rw [acceptCount, h]
  exact Cslib.Complexity.acceptCount_zero _ ()

/-- Every random string of length `V.coins a` is accepted if and only if `V.acceptCount a π`
equals `2 ^ V.coins a`. -/
theorem acceptCount_eq_two_pow_iff (V : PCPVerifier α) (a : α) (π : List Bool) :
    V.acceptCount a π = 2 ^ V.coins a ↔
      ∀ ρ : List Bool, ρ.length = V.coins a → V.accepts a π ρ = true := by
  have hsum := Cslib.Complexity.acceptCount_add_acceptCount_not
    (fun p : Unit × List Bool => V.accepts a π p.2) () (V.coins a)
  have hiff : V.acceptCount a π = 2 ^ V.coins a ↔
      Cslib.Complexity.acceptCount (fun p : Unit × List Bool => !V.accepts a π p.2)
        () (V.coins a) = 0 := by
    unfold acceptCount
    omega
  rw [hiff, Cslib.Complexity.acceptCount_eq_zero_iff]
  refine ⟨fun h ρ hρ => ?_, fun h w => by simpa using h (List.ofFn w) List.length_ofFn⟩
  have hof : List.ofFn (fun i : Fin (V.coins a) => ρ[i.val]'(hρ.symm ▸ i.isLt)) = ρ :=
    List.ext_getElem (by simp [hρ]) (by simp)
  simpa only [hof, Bool.not_eq_false'] using h (fun i => ρ[i.val]'(hρ.symm ▸ i.isLt))

end Semantics

section PolyTime

variable {α : Type}

/-- A verifier is polynomial-time, with respect to the encoding `enc` of instances, when its
number of random bits (in unary), its queried positions (in binary) and its verdict (on
`PCPVerdictInput α` encoded by `encPCPVerdictInput enc`) are computable in polynomial time.
Measuring `coins` in unary ensures `V.coins a ≤ poly(|enc a|)`, so the combined input `(a, ρ)` to
`queries` and `verdict` has length polynomial in `|enc a|`. -/
structure PolyTime (enc : α ↪ List Bool) (V : PCPVerifier α) : Prop where
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins : ComputableInPolyTime V.coins enc encUnary
  /-- The queried positions are computable in polynomial time, in binary. -/
  queries : ComputableInPolyTime V.queries (encProd enc encBits) (encList encNat)
  /-- The verdict is computable in polynomial time. -/
  verdict : ComputableInPolyTime V.verdict (encPCPVerdictInput enc) encBool

/-- Every polynomial-time PCP verifier uses at most polynomially many random bits in the encoded
instance length, regardless of the external randomness parameter `r`. -/
theorem PolyTime.exists_coins_le_poly {enc : α ↪ List Bool} {V : PCPVerifier α}
    (hV : V.PolyTime enc) : ∃ c d : ℕ, ∀ a, V.coins a ≤ c * ((enc a).length + 1) ^ d := by
  simpa only [encUnary_apply, List.length_replicate] using hV.coins.polyBounded_length.exists_le

end PolyTime

end PCPVerifier

section VerifierSpec

variable {α : Type*}

/-- `V` is a non-adaptive verifier for `A` using at most `r n` random bits and at most `q n`
queries on instances whose encoding has length `n`: every member of `A` has a proof that is
accepted for every random string, and for every non-member, every proof is accepted for at most half
of the random strings. The random strings on an instance `a` are those of length `V.coins a`. -/
structure IsPCPVerifier (enc : α ↪ List Bool) (r q : ℕ → ℕ) (V : PCPVerifier α) (A : Set α) :
    Prop where
  /-- At most `r n` random bits on an instance whose encoding has length `n`. -/
  coins_le : ∀ a, V.coins a ≤ r (enc a).length
  /-- At most `q n` queries on an instance whose encoding has length `n`. -/
  length_queries_le :
    ∀ a (ρ : List Bool), ρ.length = V.coins a → (V.queries (a, ρ)).length ≤ q (enc a).length
  /-- Completeness: every member of `A` has a proof accepted for every random string. -/
  complete :
    ∀ a ∈ A, ∃ π : List Bool, ∀ ρ : List Bool, ρ.length = V.coins a → V.accepts a π ρ = true
  /-- Soundness: on a non-member, every proof is accepted for at most half of the random
  strings. -/
  sound : ∀ a ∉ A, ∀ π : List Bool, 2 * V.acceptCount a π ≤ 2 ^ V.coins a

variable {enc : α ↪ List Bool}

/-- Weakening the randomness bound preserves `IsPCPVerifier`. -/
theorem IsPCPVerifier.mono_randomness {r r' q : ℕ → ℕ} {V : PCPVerifier α} {A : Set α}
    (hr : ∀ n, r n ≤ r' n) (h : IsPCPVerifier enc r q V A) : IsPCPVerifier enc r' q V A :=
  { h with coins_le a := (h.coins_le a).trans (hr _) }

/-- Weakening the query bound preserves `IsPCPVerifier`. -/
theorem IsPCPVerifier.mono_queries {r q q' : ℕ → ℕ} {V : PCPVerifier α} {A : Set α}
    (hq : ∀ n, q n ≤ q' n) (h : IsPCPVerifier enc r q V A) : IsPCPVerifier enc r q' V A :=
  { h with length_queries_le a ρ hρ := (h.length_queries_le a ρ hρ).trans (hq _) }

end VerifierSpec

section ComplexityClass

variable {α : Type}

/-- The non-adaptive class `PCP(r, q)` with respect to the encoding `enc` of instances: the
problems with a polynomial-time non-adaptive verifier using `O(r n)` random bits and `O(q n)`
queries on instances whose encoding has length `n` [Arora and Safra][AroraSafra1998],
[Arora and Barak, Chapter 11][AroraBarak09].

Multiplicative constants `c * r n` and `d * q n` preserve exact zero-coin (`PCP(0, q)`) and
zero-query (`PCP(r, 0)`) semantics while still allowing finitely many short inputs to be decided
directly (`PCP_mono_of_eventually_le`, `PCP_log_eq_PCP_log_add_one` in
`CslibFrontier/Computability/Complexity/Classes/PCP/Robustness.lean`). -/
def PCP (r q : ℕ → ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (V : PCPVerifier α) (c d : ℕ), V.PolyTime enc ∧
    IsPCPVerifier enc (fun n => c * r n) (fun n => d * q n) V A}

variable {enc : α ↪ List Bool}

/-- Characterization of membership in `PCP r q enc`. -/
theorem mem_PCP {r q : ℕ → ℕ} {A : Set α} : A ∈ PCP r q enc ↔
    ∃ (V : PCPVerifier α) (c d : ℕ), V.PolyTime enc ∧
      IsPCPVerifier enc (fun n => c * r n) (fun n => d * q n) V A :=
  Iff.rfl

/-- More randomness gives a larger class. -/
theorem PCP_mono_randomness {r r' q : ℕ → ℕ} (hr : ∀ n, r n ≤ r' n) :
    PCP r q enc ⊆ PCP r' q enc :=
  fun _ ⟨V, c, d, hV, h⟩ => ⟨V, c, d, hV, h.mono_randomness fun n => Nat.mul_le_mul_left c (hr n)⟩

/-- More queries give a larger class. -/
theorem PCP_mono_queries {r q q' : ℕ → ℕ} (hq : ∀ n, q n ≤ q' n) : PCP r q enc ⊆ PCP r q' enc :=
  fun _ ⟨V, c, d, hV, h⟩ => ⟨V, c, d, hV, h.mono_queries fun n => Nat.mul_le_mul_left d (hq n)⟩

end ComplexityClass

end Cslib.Complexity
