/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords
public import CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching

/-!
# The actual packed graph endpoint tape as native linker input

The matching sweep emits two ordered links per consumer, four words per link. Reindexing
these links leaves their physical tape unchanged and gives the literal words for the
corresponding signed processor family.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

open PairSweep
open Cslib.Probability BinaryChoice Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

private def linkOrder (count : ℕ) : Fin (2 * count) ≃ Fin count × Fin 2 :=
  (finCongr (Nat.mul_comm 2 count)).trans finProdFinEquiv.symm

private theorem linkOrder_val (count : ℕ) (i : Fin (2 * count)) :
    2 * (linkOrder count i).1.val + (linkOrder count i).2.val = i.val := by
  have he : finProdFinEquiv (linkOrder count i) = (finCongr (Nat.mul_comm 2 count)) i :=
    Equiv.apply_symm_apply finProdFinEquiv _
  have hv := congrArg Fin.val he
  simp only [finProdFinEquiv_apply_val, Fin.val_cast, finCongr_apply] at hv
  omega

private def endpointOrder (count : ℕ) : Fin (2 * count) × Fin 2 ≃ Fin count × Fin 4 :=
  ((Equiv.prodCongr (linkOrder count) (Equiv.refl (Fin 2))).trans
    (Equiv.prodAssoc (Fin count) (Fin 2) (Fin 2))).trans
    (Equiv.prodCongr (Equiv.refl (Fin count)) finProdFinEquiv)

private theorem endpointOrder_address (count : ℕ) (u : Fin (2 * count) × Fin 2) :
    8 * (endpointOrder count u).1.val + 2 * (endpointOrder count u).2.val =
      4 * u.1.val + 2 * u.2.val := by
  have hi := linkOrder_val count u.1
  change 8 * (linkOrder count u.1).1.val +
      2 * (finProdFinEquiv ((linkOrder count u.1).2, u.2)).val = _
  rw [finProdFinEquiv_apply_val]
  change 8 * (linkOrder count u.1).1.val + 2 * (u.2.val + 2 * (linkOrder count u.1).2.val) = _
  omega

/-- A well-formed Section 13 matching from the compiler's actual packed physical positions. -/
def packedDiagram (L : PairSweep.Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (program : Desc) (n : ℕ) (hn : 24 ≤ n)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (literal : Slot ((L.wireCount + L.count) ⌈/⌉ (n / 24)) n → Bool) :
    Diagram ((L.wireCount + L.count) ⌈/⌉ (n / 24)) n (2 * L.count) where
  endpoint := (endpointOrder L.count).toEmbedding.trans
    (matchedPackedPorts L m h program n hn hhead)
  literal := literal

/-- The matching sweep's eight-word consumer rows are the linker's four-word link rows. -/
theorem packedDiagram_tape (L : PairSweep.Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (program : Desc) (n : ℕ) (hn : 24 ≤ n)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (literal : Slot ((L.wireCount + L.count) ⌈/⌉ (n / 24)) n → Bool)
    (src : ℕ) (mem : ℕ → ℕ)
    (hpair : ∀ (i : Fin L.count) (j : Fin 4),
      let s := matchedPackedPorts L m h program n hn hhead (i, j)
      mem (src + 8 * i.val + 2 * j.val) = s.1.val ∧
        mem (src + 8 * i.val + 2 * j.val + 1) = s.2.val) :
    EndpointTape (packedDiagram L m h program n hn hhead literal) src mem := by
  constructor
  · intro u
    let a := endpointOrder L.count u
    have ha := endpointOrder_address L.count u
    have hm := (hpair a.1 a.2).1
    have he : src + 4 * u.1.val + 2 * u.2.val = src + 8 * a.1.val + 2 * a.2.val := by
      change 8 * a.1.val + 2 * a.2.val = _ at ha
      omega
    rw [he]
    exact hm
  · intro u
    let a := endpointOrder L.count u
    have ha := endpointOrder_address L.count u
    have hm := (hpair a.1 a.2).2
    have he : src + 4 * u.1.val + 2 * u.2.val + 1 = src + 8 * a.1.val + 2 * a.2.val + 1 := by
      change 8 * a.1.val + 2 * a.2.val = _ at ha
      omega
    rw [he]
    exact hm

/-- The actual packed matching yields the rectangular signed processor words with one fair
choice for each of its two links per consumer. -/
theorem packedDiagram_exec (L : PairSweep.Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (program : Desc) (n : ℕ) (hn : 24 ≤ n)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (literal : Slot ((L.wireCount + L.count) ⌈/⌉ (n / 24)) n → Bool)
    (w src base : ℕ) (mem : ℕ → ℕ)
    (hpair : ∀ (i : Fin L.count) (j : Fin 4),
      let s := matchedPackedPorts L m h program n hn hhead (i, j)
      mem (src + 8 * i.val + 2 * j.val) = s.1.val ∧
        mem (src + 8 * i.val + 2 * j.val + 1) = s.2.val)
    (hsep : src + 8 * L.count ≤ base)
    (hfit : Fits w (base + ((L.wireCount + L.count) ⌈/⌉ (n / 24)) * n))
    (hlit : LiteralTape (packedDiagram L m h program n hn hhead literal) base mem) :
    let D := packedDiagram L m h program n hn hhead literal
    ExecRandLaw w code (initial src (2 * L.count) base n mem)
      (fun y => ∀ j, j ∉ Set.range (address base ∘ D.endpoint) → y.mem j = mem j)
      (ticks (2 * L.count)) (2 * L.count)
      (fun y (i : Fin ((L.wireCount + L.count) ⌈/⌉ (n / 24))) (j : Fin n) =>
        decide (y.mem (address base (i, j)) = 1))
      ((PMF.uniformOfFintype (BitString (2 * L.count))).map (word D)) ∧
    AtDepth (2 * L.count) (codeComp w code (initial src (2 * L.count) base n mem)) := by
  let D := packedDiagram L m h program n hn hhead literal
  obtain ⟨he, hd⟩ := exec D w src base mem (by omega) hfit
    (packedDiagram_tape L m h program n hn hhead literal src mem hpair)
  let read (m' : ℕ → ℕ) (i : Fin ((L.wireCount + L.count) ⌈/⌉ (n / 24))) (j : Fin n) :=
    decide (m' (address base (i, j)) = 1)
  refine ⟨(he.map read).congr_law ?_, hd⟩
  rw [PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype (BitString (2 * L.count))).map)
  funext bits i j
  change decide (install D base mem bits (address base (i, j)) = 1) = word D bits i j
  rw [install_word _ _ _ hlit]
  cases word D bits i j <;> rfl

end Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

end
