/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaimRow
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBodyWrite
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOccurrenceFrames
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBodyWrite
import all CslibFrontier.Computability.WordRAM.Trace.NativeRequestHeaderFields

/-! # Serialize the exact claim of a physical compressor job -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorClaimRow

open WordRAM CompressorClaims Cslib.Encoding
open WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
open WordRAM.RegisterTrace.Jobs.RequestHeaderTape
open Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay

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

/-- The gather precedes the same delimited word writer used by physical history fields. -/
noncomputable def encodeCode : Code .exact 25 :=
  Code.followedBy code (wrappedWordListCode items wrap)

/-- The native word destination is the input of the binary serializer in the next bank. -/
def encodeInitial (raw dense tmp out k jobs j : ℕ) (mem : ℕ → ℕ) : Data 25 :=
  Data.banks (initial raw dense k jobs j mem) (historyWordListInput mem dense k tmp out).regs

/-- Endpoint of the exact delimited exponent field. -/
abbrev encodeEnd : Fin 25 := Fin.natAdd 9 (8 : Fin 16)

/-- The original accepted claim table produces the exact exponent bytes for the
chosen job. The native serializer returns the endpoint for adjoining fields, and
the source table stays intact when it precedes the staging buffers. -/
theorem encode_drawn {w k jobs bits : ℕ} (raw dense tmp out : ℕ)
    (j : Fin jobs) (hw : bits ≤ w) (chosen : {xs : Words k jobs w // Admitted bits xs})
    (before mem : ℕ → ℕ) (hOne : Fits w 1) (hSrc : Fits w (raw + k * jobs))
    (hRaw : raw + k * jobs ≤ dense) (hDense : dense + k ≤ tmp)
    (hMem : ∀ a, Fits w (mem a))
    (hKeep : ∀ a < k * jobs, mem (raw + a) =
      WordRAM.GuessFrame.PackedWords.install before raw chosen.val (raw + a)) :
    let c := claimEquiv k jobs w bits hw chosen j
    let bs := encList encNat (words c)
    tmp + bs.length ≤ out → Fits w (out + (field c).length) →
    ∃ y, ExecWithin w encodeCode (encodeInitial raw dense tmp out k jobs j.val mem) y
        ((26 * w + 27) * k + 11) ∧
      y.regs encodeEnd = out + (field c).length ∧
      (∀ i : Fin (field c).length, y.mem (out + i.val) = ((field c)[i.val]).toNat) ∧
      (∀ i : Fin k, y.mem (dense + i.val) = (c i).val) ∧
      ∀ a < dense, y.mem a = mem a := by
  intro c bs hSep hOut
  have hDst : Fits w (dense + k) := hOut.of_le (by omega)
  obtain ⟨v, hv, hRead, hFrame⟩ :=
    exec_drawn raw dense j hw chosen before mem hOne hSrc hDst (.inl hRaw) hMem hKeep
  have hWords (i : Fin (words c).length) :
      v.mem (dense + i.val) = (words c)[i.val] := by
    rw [words_get]
    exact hRead ⟨i.val, by simpa only [words_length] using i.isLt⟩
  have hFits (i : Fin (words c).length) : Fits w ((words c)[i.val]) := by
    rw [words_get]
    exact lt_of_lt_of_le (c _).isLt (Nat.pow_le_pow_right Nat.two_pos hw)
  have hTmp : dense + (words c).length ≤ tmp := by simpa only [words_length] using hDense
  obtain ⟨z, hz, hMemZ, hEnd⟩ :=
    wordField_exec v.mem dense tmp out (words c) hWords hFits hTmp hSep hOut
  have hBank : (historyWordListInput v.mem dense (words c).length tmp out).mem = v.mem := rfl
  obtain ⟨y, hy, hView⟩ := ExecWithin.followedBy hv hz hBank
  have hyMem : y.mem = z.mem := congrArg (fun st : Data 16 => st.mem) hView
  have hyEnd : y.regs encodeEnd = z.regs 8 :=
    congrArg (fun st : Data 16 => st.regs 8) hView
  have hyRun : ExecWithin w encodeCode (encodeInitial raw dense tmp out k jobs j.val mem) y
      ((26 * w + 27) * k + 11) := by
    have hCost : 9 * k + 4 + ((26 * w + 18) * (words c).length + 7) ≤
        (26 * w + 27) * k + 11 := by
      rw [words_length, Nat.add_mul, Nat.add_mul]
      omega
    have hInput : Data.banks (initial raw dense k jobs j.val mem)
        (historyWordListInput v.mem dense (words c).length tmp out).regs =
        encodeInitial raw dense tmp out k jobs j.val mem := by
      rw [words_length]
      unfold encodeInitial Data.banks historyWordListInput wordListInput
        WordRAM.RegisterTrace.Jobs.RequestHeaderTape.initial
      rfl
    exact hInput ▸ hy.mono hCost
  refine ⟨y, hyRun, hyEnd.trans hEnd, ?_, ?_, ?_⟩
  · intro i
    rw [hyMem, hMemZ]
    exact writeBits_read _ _ _ i
  · intro i
    have hi := i.isLt
    rw [hyMem, hMemZ, writeBits_before _ _ _ (by omega),
      writeBits_before _ _ _ (by omega), hRead]
  · intro a ha
    rw [hyMem, hMemZ, writeBits_before _ _ _ (by omega),
      writeBits_before _ _ _ (by omega), hFrame _ (.inl ha)]

end Cslib.Circuits.Arithmetic.ParseTable.CompressorClaimRow
