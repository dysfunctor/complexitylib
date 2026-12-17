/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Cslib.Computability.Encoding.Basic
import all Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Encoding.Delimit
import all Cslib.Computability.Encoding.Delimit
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaims
public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOccurrenceFrames
public import CslibFrontier.Computability.WordRAM.RegisterBanks

/-! # Serialize the exact claim of a physical compressor job -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorClaimRow

open WordRAM CompressorClaims Cslib.Encoding

/-- The exponent words of this job in the original scalar order. -/
def words {k bits : ℕ} (c : Claim k bits) : List ℕ :=
  List.ofFn fun i => (c i).val

@[simp] theorem words_length {k bits : ℕ} (c : Claim k bits) : (words c).length = k :=
  List.length_ofFn

@[simp] theorem words_get {k bits : ℕ} (c : Claim k bits) (i : ℕ) (h : i < (words c).length) :
    (words c)[i] = (c ⟨i, (words_length c) ▸ h⟩).val :=
  List.getElem_ofFn ..

/-- The binary list field for the private descriptor's exponent words. -/
noncomputable def field {k bits : ℕ} (c : Claim k bits) : List Bool :=
  delimit (encList encNat (words c))

/-- Endpoint of the exact delimited exponent field. -/
abbrev encodeEnd : Fin 25 := Fin.natAdd 9 (8 : Fin 16)

end Cslib.Circuits.Arithmetic.ParseTable.CompressorClaimRow
