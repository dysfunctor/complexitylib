/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.PackedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import all CslibFrontier.Computability.WordRAM.Trace.PackedVertex
import all CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native emission of a packed exterior link

The fixed code computes the designated checker output coordinate and the private
payload coordinate, then writes the four words of the physical link. All surrounding memory
is preserved.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.ExteriorWrite

open Jobs Jobs.PackedAddress Circuits Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

private abbrev addrBank : Fin 10 ↪ Fin 20 := Fin.castAddEmb 10
private abbrev target : Fin 20 := 10
private abbrev checkers : Fin 20 := 11
private abbrev chunk : Fin 20 := 12
private abbrev bit : Fin 20 := 13
private abbrev privateHead : Fin 20 := 14
private abbrev one : Fin 20 := 15
private abbrev two : Fin 20 := 16
private abbrev ptr : Fin 20 := 17
private abbrev off : Fin 20 := 18
private abbrev proc : Fin 20 := 19

private def storeCode : Code .exact 20 :=
  .seq (.op (.store target (addrBank AddressReg.processor))) <|
    .seq (.op (.exactBin .add ptr target one)) <|
      .seq (.op (.store ptr (addrBank AddressReg.slot))) <|
        .seq (.op (.exactBin .add ptr ptr one)) <|
          .seq (.op (.exactBin .add proc checkers chunk)) <|
            .seq (.op (.store ptr proc)) <|
              .seq (.op (.exactBin .add ptr ptr one)) <|
                .seq (.op (.exactBin .mul off bit two)) <|
                  .seq (.op (.exactBin .add off privateHead off)) <|
                    .seq (.op (.exactBin .add off off one)) (.op (.store ptr off))

/-- One fixed native routine writes the checker processor and slot, then the private processor
and its raw payload slot. -/
def code : Code .exact 20 := .seq (pinCode.rename addrBank) storeCode

private def addrInitial (width head vertex : ℕ) (m : ℕ → ℕ) : Data 10 :=
  ⟨![0, width / 24, head, 3, 12, 9, vertex, 10, 0, 0], m⟩

/-- Initialize the routine with the output vertex, the ordered chunk position and both headers. -/
def initial (width head vertex dst workers worker k header : ℕ) (m : ℕ → ℕ) : Data 20 :=
  ⟨Fin.append (addrInitial width head vertex m).regs
    ![dst, workers, worker, k, header, 1, 2, 0, 0, 0], m⟩

private theorem initial_addr (width head vertex dst workers worker k header : ℕ) (m : ℕ → ℕ) :
    (initial width head vertex dst workers worker k header m).comap addrBank =
      addrInitial width head vertex m := by
  ext i : 2
  · simp [initial, Fin.castAddEmb]
  · rfl

private def writeData (x : Data 20) (dst sourceWorker sourceSlot privateWorker privateSlot : ℕ) :
    Data 20 :=
  let y := (((x.write dst sourceWorker).write (dst + 1) sourceSlot).write
    (dst + 2) privateWorker).write (dst + 3) privateSlot
  (((y.set ptr (dst + 2)).set proc privateWorker).set ptr (dst + 3)).set off privateSlot

private theorem store_exec (w : ℕ) (x : Data 20) (dst workers worker k header p q : ℕ)
    (hd : x.regs target = dst) (hw : x.regs checkers = workers) (hworker : x.regs chunk = worker)
    (hk : x.regs bit = k) (hh : x.regs privateHead = header) (h1 : x.regs one = 1)
    (h2 : x.regs two = 2) (hp : x.regs (addrBank AddressReg.processor) = p)
    (hq : x.regs (addrBank AddressReg.slot) = q) (hf : Fits w (dst + 4))
    (hproc : Fits w (workers + worker)) (hoff : Fits w (header + 2 * k + 1)) :
    Exec w storeCode x (writeData x dst p q (workers + worker) (header + 2 * k + 1)) 11 := by
  have hf₁ := hf.of_le (by omega : dst + 1 ≤ dst + 4)
  have hf₂ := hf.of_le (by omega : dst + 1 + 1 ≤ dst + 4)
  have hf₃ := hf.of_le (by omega : dst + 1 + 1 + 1 ≤ dst + 4)
  have hm := hoff.of_le (by omega : k * 2 ≤ header + 2 * k + 1)
  have ho := hoff.of_le (by omega : header + k * 2 ≤ header + 2 * k + 1)
  have ho' : Fits w (header + k * 2 + 1) := by simpa only [Nat.mul_comm k 2] using hoff
  refine WP.Exact.exec ?_
  wram_exec [storeCode, hd, hw, hworker, hk, hh, h1, h2, hp, hq, hf₁, hf₂, hf₃,
    hm, ho, ho', hproc]
  simp only [writeData, Data.write, Data.set, Function.update_idem, Nat.add_assoc, Nat.mul_comm k 2]

/-- Write the exact four physical coordinates of a designated exterior link in sixteen
instructions. All other memory cells are unchanged. -/
theorem code_exec (w : ℕ) {n o : ℕ} (c : Circuit signature n o) (checker processor : Desc)
    (width base dst count : ℕ) (j : Fin o) (q : Fin count) (k : Fin (width / 8))
    (m : ℕ → ℕ) (hn : 4096 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (hp : 16 * (eDesc processor).length + 64 ≤ width) (hw : Fits w width)
    (hv : Fits w ((consumerLayout c base).wireCount + (consumerLayout c base).count))
    (hworkers : Fits w
      (((consumerLayout c base).wireCount + (consumerLayout c base).count) ⌈/⌉ (width / 24) +
        count))
    (hf : Fits w (dst + 4)) :
    let V := (consumerLayout c base).wireCount + (consumerLayout c base).count
    let workers := V ⌈/⌉ (width / 24)
    let head := (delimit (eDesc checker)).length
    let pre := (processorSlotPrefix processor width).length
    let x := initial width head (n + c.size + j.val) dst workers q.val k.val pre m
    let link := exteriorLink c checker processor width base (by omega) hh j q.val k
    ∃ y, ExecWithin w code x y 16 ∧
      y.mem dst = link.sourceProcessor ∧ y.mem (dst + 1) = link.sourceSlot ∧
      y.mem (dst + 2) = link.privateProcessor ∧ y.mem (dst + 3) = link.privateSlot ∧
      ∀ a, a < dst ∨ dst + 4 ≤ a → y.mem a = m a := by
  let V := (consumerLayout c base).wireCount + (consumerLayout c base).count
  let workers := V ⌈/⌉ (width / 24)
  let head := (delimit (eDesc checker)).length
  let headP := (processorSlotPrefix processor width).length
  let vertex := n + c.size + j.val
  let x := initial width head vertex dst workers q.val k.val headP m
  let a := addrInitial width head vertex m
  have hv' : Fits w vertex := hv.of_le (outputVertex c j base).isLt.le
  obtain ⟨u, hu, hproc, hslot, hm⟩ :=
    pinCode_exec w width a rfl rfl (by omega) hh (show 10 < 12 by decide) hv' hw
  let z := u.extend addrBank x
  have hframe (r : Fin 20) (hr : 10 ≤ r.val) : z.regs r = x.regs r :=
    Data.extend_castLE_regs_of_le (hrs := by decide) u x r hr
  let slot := packedIncidenceSlot checker width V (by omega) hh (outputVertex c j base, 1)
  have hproc' : z.regs (addrBank AddressReg.processor) = slot.1.val :=
    (addrBank.injective.extend_apply ..).trans hproc
  have hslot' : z.regs (addrBank AddressReg.slot) = slot.2.val :=
    (addrBank.injective.extend_apply ..).trans (hslot.trans rfl)
  have hs' : Fits w (headP + 2 * k.val + 1) :=
    hw.of_le (processorSlotAddress_lt processor width hn hp k).le
  have hz : Exec w (pinCode.rename addrBank) x z 5 := Exec.rename addrBank.injective (by
    rw [initial_addr]
    exact hu)
  have heta := store_exec w z dst workers q.val k.val headP slot.1.val slot.2.val
    ((hframe _ (by decide)).trans rfl) ((hframe _ (by decide)).trans rfl)
    ((hframe _ (by decide)).trans rfl) ((hframe _ (by decide)).trans rfl)
    ((hframe _ (by decide)).trans rfl) ((hframe _ (by decide)).trans rfl)
    ((hframe _ (by decide)).trans rfl) hproc' hslot' hf
    (hworkers.of_le (Nat.add_le_add_left q.isLt.le _)) hs'
  refine ⟨_, (hz.seq heta).within, ?_, ?_, ?_, ?_, ?_⟩
  · simp [writeData, Data.set, Data.write, exteriorLink, slot, V]
  · simp [writeData, Data.set, Data.write, exteriorLink, slot, V]
  · simp [writeData, Data.set, Data.write, exteriorLink, workers, V]
  · simp [writeData, Data.set, Data.write, exteriorLink, processorSlotAddress, headP]
  · intro p hp
    have hm' : z.mem = m := hm
    change Function.update (Function.update (Function.update (Function.update z.mem dst _)
      (dst + 1) _) (dst + 2) _) (dst + 3) _ p = _
    rw [Function.update_of_ne (by rcases hp with h | h <;> omega),
      Function.update_of_ne (by rcases hp with h | h <;> omega),
      Function.update_of_ne (by rcases hp with h | h <;> omega),
      Function.update_of_ne (by rcases hp with h | h <;> omega), hm']

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.ExteriorWrite
