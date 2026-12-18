/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Degree

/-!
# Computability within resource bounds up to constant factors

Upstream `Turing.MultiTapeTM.ComputableInTimeAndSpace f encIn encOut t s` asks for a machine with a
binary alphabet and finitely many states that computes `f` within time `t a` and work space `s a`
on every input `a`. This file names the bounds that hold up to constant factors. Time and space
are independent bounds: a space bound is never derived from a time bound.

## Textbook (uncharged) transducer bounds

In the standard multi-tape model, the read-only input tape and the write-only, append-only output
tape are not charged to workspace, so a transducer may emit an output much longer than its
workspace [Arora and Barak, Chapter 4][AroraBarak09] [Papadimitriou, Section 2.5][Papadimitriou94]:

* `Turing.MultiTapeTM.ComputableInO f encIn encOut T S`: time `O(T a)` and work space `O(S a)`,
  with output uncharged.
* `Turing.MultiTapeTM.ComputableInSpace f encIn encOut S`: work space `O(S a)`, in some time, with
  output uncharged. `Turing.MultiTapeTM.ComputableInLogSpace` is the specialization
  `S a = Nat.log2 (encIn a).length`.

## Output-charged bounds

For materializing machine combinators that store intermediate values on work tapes, the following
variants also bound `(encOut (f a)).length` by the space bound:

* `Turing.MultiTapeTM.ComputableInOWithOutput f encIn encOut T S`: time `O(T a)`, work space
  `O(S a)`, and encoded output length `O(S a)`.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput f encIn encOut S`: work space `O(S a)` and
  encoded output length `O(S a)`, in some time.
* `Turing.MultiTapeTM.ComputableInPolySpace f encIn encOut`: polynomial work space and polynomial
  encoded output length, in some time (the standard convention for polynomial-space functions).

At sublinear bounds, `ComputableInOWithOutput` and `ComputableInSpaceWithOutput` are strictly
stronger than `ComputableInO` and `ComputableInSpace`. For instance, the identity on words is in
`ComputableInLogSpace` (hence in `ComputableInSpace` for `Nat.log2`), but not in
`ComputableInSpaceWithOutput` for `Nat.log2`, since its output is as long as its input. The
output-charge condition costs nothing for decision problems, whose outputs are single bits.

The bounds `T` and `S` are any functions of the input, not only of the length of its encoding, so
that they can be stated in several measures of the input.

`ComputableInDegree` separately bounds time and workspace in degree `d` and encoded output in
degree `e`; both degrees may be zero, with one realizing machine for all inputs. It does not
charge output length to workspace.

The public resource calculus uses plain machine certificates. Internal construction proofs can
normalize a realizing machine to clear its work tapes and rewind its heads, preserving independent
asymptotic time and workspace bounds. Polynomial space uses the plain predicate
`Turing.MultiTapeTM.ComputableInPolySpace`.

## Main definitions

* `Turing.MultiTapeTM.ComputableInO`: uncharged time and work-space bounds up to constants.
* `Turing.MultiTapeTM.ComputableInSpace`: uncharged work-space bound up to constants, in some time.
* `Turing.MultiTapeTM.ComputableInOWithOutput`: time and work-space bounds up to constants with
  encoded output charged to the space bound.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput`: work-space bound up to constants with encoded
  output charged to the space bound, in some time.
* `Turing.MultiTapeTM.ComputableInPolySpace`: computability within polynomial space and polynomial
  output length.
* `Turing.MultiTapeTM.ComputableInDegree`: independent time/workspace and encoded-output degrees
  with a single realizing machine; degrees `1 1` give linear time and workspace.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Chapter 4][AroraBarak09]
* [C. H. Papadimitriou, *Computational Complexity*, Section 2.5][Papadimitriou94]
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {α β : Type*}

/-- `f` is computable within time `O(T a)` and work space `O(S a)` on the input `a`: for a
constant `c`, some machine computes `f` within time `c * (T a + 1)` and work space
`c * (S a + 1)`. The read-only input tape and the write-only, append-only output tape are not
charged [Arora and Barak, Chapter 4][AroraBarak09] [Papadimitriou, Section 2.5][Papadimitriou94].
-/
def ComputableInO (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (T S : α → ℕ) :
    Prop :=
  ∃ c, ComputableInTimeAndSpace f encIn encOut (fun a => c * (T a + 1)) fun a => c * (S a + 1)

/-- `f` is computable within work space `O(S a)` on the input `a`, in some time: for a constant
`c`, some machine computes `f` within some time and work space `c * (S a + 1)`. The read-only
input tape and the write-only, append-only output tape are not charged
[Arora and Barak, Chapter 4][AroraBarak09] [Papadimitriou, Section 2.5][Papadimitriou94].

`Turing.MultiTapeTM.ComputableInLogSpace` is the specialization `S a = Nat.log2 (encIn a).length`
of this predicate. -/
def ComputableInSpace (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (S : α → ℕ) :
    Prop :=
  ∃ (t : α → ℕ) (c : ℕ), ComputableInTimeAndSpace f encIn encOut t (fun a => c * (S a + 1))

/-- `f` is computable within time `O(T a)` and space `O(S a)` on the input `a`, and its encoded
value has length `O(S a)`: for a constant `c`, some machine computes `f` within time
`c * (T a + 1)` and work space `c * (S a + 1)`, and `encOut (f a)` has length at most
`c * (S a + 1)`.

Unlike `ComputableInO`, the encoded output is charged to the space bound; see the module
documentation. -/
def ComputableInOWithOutput (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (T S : α → ℕ) : Prop :=
  ∃ c, ComputableInTimeAndSpace f encIn encOut (fun a => c * (T a + 1)) (fun a => c * (S a + 1)) ∧
    ∀ a, (encOut (f a)).length ≤ c * (S a + 1)

/-- `f` is computable within space `O(S a)` on the input `a`, in some time, and its encoded value
has length `O(S a)`: for a constant `c`, some machine computes `f` within some time and work space
`c * (S a + 1)`, and `encOut (f a)` has length at most `c * (S a + 1)`.

Unlike textbook transducer space (`ComputableInSpace`, including
`Turing.MultiTapeTM.ComputableInLogSpace`), the encoded output is charged to the space bound. At
sublinear bounds this notion is strictly stronger than `ComputableInSpace`: with
`S a = Nat.log2 (encIn a).length` it implies `Turing.MultiTapeTM.ComputableInLogSpace`, but not
conversely. See the module documentation. -/
def ComputableInSpaceWithOutput (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (S : α → ℕ) : Prop :=
  ∃ (t : α → ℕ) (c : ℕ), ComputableInTimeAndSpace f encIn encOut t (fun a => c * (S a + 1)) ∧
    ∀ a, (encOut (f a)).length ≤ c * (S a + 1)

/-- `f` is computable within polynomial space, in some time, and its encoded value has polynomial
length: for a polynomially bounded `s`, some machine computes `f` within some time and space
`s n` on encoded inputs of length `n`, and `encOut (f a)` has length at most `s n`. -/
def ComputableInPolySpace (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (t : α → ℕ) (s : ℕ → ℕ), Cslib.PolynomiallyBounded s ∧
    ComputableInTimeAndSpace f encIn encOut t (fun a => s (encIn a).length) ∧
    ∀ a, (encOut (f a)).length ≤ s (encIn a).length

/-- Polynomial time and work space of degree `d`, and encoded output growth of degree `e`.
The realization is one machine for all inputs. Both degrees may be zero. -/
def ComputableInDegree (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (d e : ℕ) : Prop :=
  (∃ t s, DegreeBounded (fun a => (encIn a).length) t d ∧
    DegreeBounded (fun a => (encIn a).length) s d ∧
    ComputableInTimeAndSpace f encIn encOut t s) ∧
  DegreeBounded (fun a => (encIn a).length) (fun a => (encOut (f a)).length) e

end Turing.MultiTapeTM
