/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption.CoinTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialQueries
import CslibFrontier.Tactic.PolyTime

/-!
# Callback-sensitive native bounds for bit-encryption replay

The existing saved-tape evaluator retains separate callback time, workspace and ciphertext-size
bounds. Its preparation polynomial is chosen before the callback and its bounds. Every actual
padded row is charged, including on short tapes; no well-formed tape premise is imposed.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.exists_encryptBitsCoins_time_bound_of_length`: raw padded-row
  bound with actual callback costs and output lengths.
* `Cslib.Crypto.Homomorphic.Scheme.exists_encryptBitsCoins_time_bound`: native replay with
  linear dependence on the maximum participating callback time and separate peak workspace.

These are original quantitative execution refinements. They do not compare primitive encryption
costs with an adversary's runtime or establish Gentry's relative reduction-runtime bound.
-/

public section

namespace Cslib.Crypto.Homomorphic.Scheme

open Turing.MultiTapeTM

/-- The actual saved-tape evaluator retains callback clocks and output lengths on its raw padded
rows. No encryption law or supported-input premise is needed for this native bound. The polynomial
for constructing rows is chosen before the evaluator and every resource family; output lengths
and callback costs are kept explicit until a consumer supplies its bounds. -/
theorem exists_encryptBitsCoins_time_bound_of_length
    {α : Type} {input : α ↪ List Bool} {n encCoins : α → ℕ}
    {pk bits tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hcoins : ComputableInPolyTime encCoins input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbits : ComputableInPolyTime bits input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (T S : (ℕ × List Bool × Bool) × List Bool → ℕ),
      ComputableInOWithOutput (fun p => evaluate p.1 p.2)
        (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits T S →
      ∀ R Q L : α → ℕ,
      (∀ a, ∀ row ∈ (bits a).zip (BitString.listRows (bits a).length (encCoins a) (tape a)),
        T ((n a, pk a, row.1), row.2) ≤ R a) →
      (∀ a, ∀ row ∈ (bits a).zip (BitString.listRows (bits a).length (encCoins a) (tape a)),
        S ((n a, pk a, row.1), row.2) ≤ Q a) →
      (∀ a, ∀ row ∈ (bits a).zip (BitString.listRows (bits a).length (encCoins a) (tape a)),
        (evaluate (n a, pk a, row.1) row.2).length ≤ L a) →
      ComputableInOWithOutput (fun a => encryptBitsCoins evaluate (n a) (encCoins a)
        (pk a) (bits a) (tape a)) input (encList encBits)
        (fun a => P (input a).length + ((bits a).length + 1) *
          (R a + (bits a).length * (L a + 1)))
        (fun a => P (input a).length + Q a + (bits a).length * (L a + 1)) := by
  let rows := fun a => (bits a).zip
    (BitString.listRows (bits a).length (encCoins a) (tape a))
  let arg := fun p : (ℕ × List Bool) × (Bool × List Bool) => ((p.1.1, p.1.2, p.2.1), p.2.2)
  have _ := ComputableInPolyTime.bitsToList.comp hbits
  obtain ⟨P, hP, hmap⟩ := ComputableInOWithOutput.exists_map_queries_bound (eo := encBits)
    (ComputableInPolyTime.mapWith (encP := encProd encUnary encBits)
      (encA := encProd encBool encBits) (f := arg) (by polytime [arg]) (hn.prod hpk)
      (by polytime [rows] : ComputableInPolyTime rows input (encList (encProd encBool encBits))))
  refine ⟨P, hP, ?_⟩
  intro evaluate T S hevaluate R Q L htime hspace hlength
  have h := hmap (fun p => evaluate p.1 p.2) T S hevaluate R Q L
    (fun a => List.forall_mem_map.mpr (htime a)) (fun a => List.forall_mem_map.mpr (hspace a))
    (fun a => List.forall_mem_map.mpr (hlength a))
  simp only [List.length_map, rows, List.length_zip, BitString.length_listRows, min_self] at h
  exact h.of_enc_eq fun a => by simp [encryptBitsCoins, List.map_map, arg,
    ← List.map_uncurry_zip_eq_zipWith, Function.comp_def]

/-- The polynomial for preparing the actual seed rows is independent of the encryption callback
and of its time, workspace and output bounds. Only participating rows need satisfy those bounds.
Every padded row is an actual encryption seed, so the ciphertext bound is derived from encryption
support even for malformed tapes. Big-O constants may depend on the fixed callback certificate.
The workspace charge retains the serialized ciphertext list and the largest callback workspace.
All input functions, including the unary seed width and the complete raw tape, are charged. -/
theorem exists_encryptBitsCoins_time_bound
    {α : Type} {input : α ↪ List Bool} {n encCoins : α → ℕ}
    {pk bits tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hcoins : ComputableInPolyTime encCoins input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbits : ComputableInPolyTime bits input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (E : Scheme) (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (T S : (ℕ × List Bool × Bool) × List Bool → ℕ),
      ComputableInOWithOutput (fun p => evaluate p.1 p.2)
        (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits T S →
      (∀ a, ∀ bit ∈ bits a, ProbComp.eval (E.encrypt (n a) (pk a) bit) =
        (BitString.uniformList (encCoins a)).map (evaluate (n a, pk a, bit))) →
      ∀ R Q L : α → ℕ,
      (∀ a, ∀ row ∈ (bits a).zip (BitString.listRows (bits a).length (encCoins a) (tape a)),
        T ((n a, pk a, row.1), row.2) ≤ R a) →
      (∀ a, ∀ row ∈ (bits a).zip (BitString.listRows (bits a).length (encCoins a) (tape a)),
        S ((n a, pk a, row.1), row.2) ≤ Q a) →
      (∀ a, ∀ bit ∈ bits a, ∀ ciphertext ∈
        (ProbComp.eval (E.encrypt (n a) (pk a) bit)).support, ciphertext.length ≤ L a) →
      ComputableInOWithOutput (fun a => encryptBitsCoins evaluate (n a) (encCoins a)
        (pk a) (bits a) (tape a)) input (encList encBits)
        (fun a => P (input a).length + ((bits a).length + 1) *
          (R a + (bits a).length * (L a + 1)))
        (fun a => P (input a).length + Q a + (bits a).length * (L a + 1)) := by
  obtain ⟨P, hP, hraw⟩ := exists_encryptBitsCoins_time_bound_of_length hn hcoins hpk hbits htape
  refine ⟨P, hP, ?_⟩
  intro E evaluate T S hevaluate hencrypt R Q L htime hspace hciphertext
  apply hraw evaluate T S hevaluate R Q L htime hspace
  intro a row hrow
  obtain ⟨hbit, hseed⟩ := List.of_mem_zip hrow
  apply hciphertext a row.1 hbit
  rw [hencrypt a row.1 hbit]
  apply (PMF.mem_support_map_iff _ _ _).mpr
  exact ⟨row.2, BitString.mem_support_uniformList_iff.mpr
    (BitString.length_of_mem_listRows hseed), rfl⟩

end Cslib.Crypto.Homomorphic.Scheme
