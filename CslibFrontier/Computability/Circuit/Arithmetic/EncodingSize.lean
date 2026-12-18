/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize

/-!
# Bounding the binary encoding of an arithmetic circuit

The complete serialized code of an arithmetic circuit, with its operation tags, constants, wire
numbers, outputs and framing, has length linear in the number of gates once a bound on the encoded
operations and a bound on the encoded wire references are given. Constants are charged through the
bound on the operations, so the same statement covers a fixed finite carrier, residues below a
binary modulus and integers of bounded bit length.

## Main results

* `Cslib.Circuits.Arithmetic.length_encCode_le`: the encoded code of an arithmetic circuit, in its
  gate count, a bound on its encoded operations and a bound on its encoded wire references.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM

/-- The encoded code of an arithmetic circuit with `M` outputs has length at most
`2 * (size * (2 * (2 * P + 1 + 2 * (2 * L + 1)) + 1)) + 1 + M * (2 * L + 1)` when every operation
of its gate list encodes in at most `P` bits and every wire reference in at most `L` bits. Each
gate has at most two arguments. -/
theorem length_encCode_le {F : Type} (eF : F ↪ List Bool) {N M : ℕ}
    (c : Circuit (arithSignature F) N M) {P L : ℕ}
    (hop : ∀ g ∈ c.code.1, (ArithOp.encoding eF g.1).length ≤ P)
    (hwire : ∀ w : Wire N c.size, (encNat w.toNat).length ≤ L) :
    (Circuit.encCode (ArithOp.encoding eF) c.code).length ≤
      2 * (c.size * (2 * (2 * P + 1 + 2 * (2 * L + 1)) + 1)) + 1 + M * (2 * L + 1) :=
  Circuit.length_encCode_le_of_arity_le c (ArithOp.encoding eF) (K := 2) (P := P) (L := L)
    (fun k => show ArithOp.arity F (c.program.lines k).op ≤ 2 from
      by cases (c.program.lines k).op <;> simp)
    hop hwire

end Cslib.Circuits.Arithmetic
