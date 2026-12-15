/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorTallyCounters
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
public import CslibFrontier.Computability.WordRAM.RecordTally

/-!
# A common order for record counts and scalar advice

The native record histogram and the compressor product read the same dense
counter order. An empty counter bank makes the final word at a parameter's
physical address exactly its decoded multiplicity.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords

open Cslib.WordRAM

variable {m s n : ℕ}

/-- The scalar representatives in the physical order of their parameter counters. -/
def counterScalars (scalar : Param m s n → ℕ) : List ℕ :=
  List.ofFn (scalar ∘ (counterIndex m s n).symm)

/-- There is one scalar advice word per counter cell. -/
@[simp] theorem counterScalars_length (scalar : Param m s n → ℕ) :
    (counterScalars scalar).length = counterSpan m s n := by
  exact List.length_ofFn

/-- Reading the dense bank in physical order pairs each scalar with its own parameter count. -/
theorem counterMonomial_eq_histogram (p base : ℕ) (scalar : Param m s n → ℕ)
    (xs : List (Param m s n)) (mem : ℕ → ℕ)
    (h : ∀ a, mem (base + (counterIndex m s n a).val) =
      Multiset.toFinsupp (xs : Multiset (Param m s n)) a) :
    compressorCounterMonomial p (counterScalars scalar) base mem =
      ∏ a : Param m s n,
        (scalar a : ZMod p) ^ Multiset.toFinsupp (xs : Multiset (Param m s n)) a := by
  rw [compressorCounterMonomial, List.prod_ofFn]
  apply Fintype.prod_equiv <| (finCongr (counterScalars_length scalar)).trans
    (counterIndex m s n).symm
  intro i
  have hindex : (counterIndex m s n ((counterIndex m s n).symm (Fin.cast
      (counterScalars_length scalar) i))).val = i.val := by simp
  have hread := h ((counterIndex m s n).symm (Fin.cast (counterScalars_length scalar) i))
  rw [hindex] at hread
  rw [hread]
  congr 3
  simp only [counterScalars, List.getElem_ofFn]
  rfl

/-- Every packed exponent fits a width that holds the number of decoded records. -/
theorem histogram_lt_of_length_lt (xs : List (Param m s n)) {width : ℕ}
    (h : xs.length < 2 ^ width) (a : Param m s n) :
    Multiset.toFinsupp (xs : Multiset (Param m s n)) a < 2 ^ width := by
  rw [Multiset.toFinsupp_apply]
  exact (Multiset.count_le_card a _).trans_lt (by rwa [Multiset.coe_card])

/-- Index the native tally by the physical mixed-radix counter order. -/
theorem packed_histogram_exec {w : ℕ} (xs : List (Param m s n)) (src base : ℕ)
    (mem : ℕ → ℕ) (hsep : src + xs.length ≤ base) (hcur : Fits w (src + xs.length))
    (hin : ∀ i (hi : i < xs.length),
      mem (src + i) = base + (counterIndex m s n xs[i]).val)
    (hzero : ∀ j < counterSpan m s n, mem (base + j) = 0)
    (hfit : Fits w (base + counterSpan m s n)) :
    ∃ y, Exec w RecordTally.code (RecordTally.initial src xs.length mem) y (8 * xs.length + 2) ∧
      (∀ a, y.mem (base + (counterIndex m s n a).val) =
        Multiset.toFinsupp (xs : Multiset (Param m s n)) a) ∧
      ∀ j, j < base ∨ base + counterSpan m s n ≤ j → y.mem j = mem j := by
  let addr (a : Param m s n) : ℕ := base + (counterIndex m s n a).val
  have hinj : Function.Injective addr := fun a b h =>
    (counterIndex m s n).injective (Fin.ext (Nat.add_left_cancel h))
  let addresses := xs.map addr
  have len : addresses.length = xs.length := List.length_map addr
  have atAddr {b : ℕ} (hb : b ∈ addresses) : ∃ a, addr a = b := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨a, rfl⟩
  have count (a : Param m s n) :
      addresses.count (addr a) = Multiset.toFinsupp (xs : Multiset (Param m s n)) a := by
    rw [Multiset.toFinsupp_apply, ← Multiset.count_map_eq_count' addr _ hinj,
      Multiset.map_coe, Multiset.coe_count]
  have count_le (a : Param m s n) :
      Multiset.toFinsupp (xs : Multiset (Param m s n)) a ≤ xs.length := by
    rw [Multiset.toFinsupp_apply, ← Multiset.coe_card]
    exact Multiset.count_le_card a _
  have hlt (a : Param m s n) : addr a < base + counterSpan m s n :=
    Nat.add_lt_add_left (counterIndex m s n a).isLt base
  let x := RecordTally.initial src xs.length mem
  rcases Nat.eq_zero_or_pos xs.length with hnil | hpos
  · obtain rfl := List.eq_nil_of_length_eq_zero hnil
    refine ⟨x, .loop_exit (by simp [RecordTally.initial, Cond.holds_lt]), fun a => ?_,
      fun _ _ => rfl⟩
    simp [x, RecordTally.initial, hzero _ (counterIndex m s n a).isLt]
  obtain ⟨y, run, counts, _⟩ := RecordTally.address_counts_exec w addresses x rfl rfl len.symm
    (by rw [len]; exact hcur)
    (fun i hi => by
      change mem (src + i) = addresses[i]
      simpa only [addresses, addr, List.getElem_map] using hin i (len ▸ hi))
    (fun b hb => by
      obtain ⟨a, rfl⟩ := atAddr hb
      rw [len]
      exact Or.inr (hsep.trans (Nat.le_add_right ..)))
    (fun b hb => by
      obtain ⟨a, rfl⟩ := atAddr hb
      change Fits w (mem (addr a) + _)
      rw [hzero _ (counterIndex m s n a).isLt, Nat.zero_add, count]
      exact hcur.of_le ((count_le a).trans (Nat.le_add_left ..)))
    (fun b hb => by
      obtain ⟨a, rfl⟩ := atAddr hb
      exact hfit.of_le (hlt a).le)
    (hcur.of_le (by omega))
  refine ⟨y, by rwa [len] at run, fun a => ?_, fun j hj => ?_⟩
  · change y.mem (addr a) = _
    rw [counts, count]
    change mem (addr a) + _ = _
    rw [hzero _ (counterIndex m s n a).isLt, Nat.zero_add]
  · have outside : j ∉ addresses := by
      intro h
      obtain ⟨a, rfl⟩ := atAddr h
      have := hlt a
      simp only [addr] at hj
      omega
    rw [counts, List.count_eq_zero.mpr outside, Nat.add_zero]
    rfl

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords

end
