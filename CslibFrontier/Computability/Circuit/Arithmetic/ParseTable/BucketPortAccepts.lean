/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BucketOldChecks
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBorderResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RelayPortAccepts
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHeaderFits
import CslibFrontier.Tactic.Fits

/-!
# The bucket request of an owner reads its four ports

A local job checks each old factor of the physical clock with its owner verdict, which reads the
four ports of the owner from its old output. On the padded numbered butterfly level these are the
four port words side by side
(`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.levelRec_paddedButterfly`).
Away from cursor zero the owner sends them to the relay verifier
(`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.portRelay_accepts`). This file handles cursor zero:
the owner sends a literal bucket lead followed by the four ports, and the bucket machine of
`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.exists_verifiesOldBucket` evaluates the bucket
factor on it.

The lead is the start of the bucket request whose history tape is the four ports side by side:
the word width `2 * w + 16`, the step budget of the bucket program and the history frame, whose
header is the register image of the bucket verifier and whose four port slices start at
`0, D, 2D, 3D`. It depends only on public data. On the border grid `BorderBucketBounds`, every
size premise of `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.VerifiesOldBucket` holds, so the
bucket machine halts on the request with the clock's tensor at the position. With the halting
terminal test this tensor is `0` or `1`, so the request accepts exactly when the factor is one.

## Main definitions

* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.portCut`: the slice of each of four ports side by
  side.
* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.bucketLead`: the literal bucket request of a
  position before its four ports.

## Main results

* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.portBucket_accepts`: at cursor zero, on the border
  grid, the bucket verifier accepts the bucket lead followed by the four ports exactly when the
  padded clock's tensor is one.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Checking the private counts” (p. 62)]
  [OpenAI2026HamiltonianPermanent]
-/

public section

open Cslib.BitString.TapeField

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.PhysicalBucket SlotDirection BinaryLane
open Butterfly.Chronological.Fetch Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program BorderBucketBounds)
open Turing Turing.MultiTapeTM Universal

/-- The slice of port `i` among four ports of `D` bits side by side: it starts at `i * D`. -/
@[expose] def portCut (D : ℕ) (i : Fin 4) : Slice (4 * D) D :=
  ⟨i.val * D, by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt⟩

/-- The slice of port `i` reads port `i` of the four ports side by side. -/
private theorem read_portCut {D : ℕ} (fields : Fin 4 → BitString D) (i : Fin 4) (j : Fin D) :
    BitString.sliceBits (BitString.blocksEquiv.symm fields) (portCut D i).start D j =
      fields i j := by
  rw [BitString.sliceBits_apply_of_lt _ _ ((Nat.add_lt_add_left j.isLt _).trans_le
    (portCut D i).endpoint), show (⟨(portCut D i).start + j.val, _⟩ : Fin (4 * D)) =
      finProdFinEquiv (i, j) from Fin.ext (by simp [portCut, Nat.mul_comm, Nat.add_comm]),
    BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]

local notation "P" => program.map Jobs.Instruction.native

/-- The literal bucket request of the position `pos` for the linked program, before its four
ports: the word width `2 * w + 16` in unary, the step budget `PhysicalBucket.ticks` in binary,
and the framed history frame whose header is the register image of `BucketVerifier.initial` with
zero scratch banks and whose port slices are `portCut`. Followed by the four ports side by side,
it is the `PhysicalBucket.requestEncoding` of that frame over them. -/
@[expose] noncomputable def bucketLead (h low t k w : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (start : PublicWiring.Row 115 k)
    (pos : Position h) : List Bool :=
  let slice := Clock.bucketAdvice h low t advice pos.2
  let zero q : Data q := ⟨fun _ => 0, fun _ => 0⟩
  let head := (BucketVerifier.initial (instructionArea h low 115 k w slice.length (P).length) pos
    low t 115 k inputBase (inputFixed h low 115 k w) (inputClip h low 115 k w) advice (fun _ => 0)
    (zero 262) (zero 528) (zero 235) (zero 79)).regs
  let frame := historyRawFrame h low head start slice P (portCut (inputPortSize h low 115 k w))
  delimit (encUnary (2 * w + 16)) ++ delimit (encNat (PhysicalBucket.ticks pos.2 low t 115 k w)) ++
    delimit (RawFrame.encoding frame)

/-- The exact arithmetic of a `w`-bit word fits the private word of `2 * w + 16` bits. -/
private theorem budget_fits (w : ℕ) : Fits (2 * w + 16) (Chronological.Arithmetic.budget w) := by
  have hz : 1 ≤ 2 ^ w := Nat.two_pow_pos _
  have hw : w ≤ 2 ^ w := Nat.lt_two_pow_self.le
  have hzz : 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.le_mul_of_pos_left _ hz
  calc Chronological.Arithmetic.budget w ≤ 36 * (2 ^ w * 2 ^ w) := by
        unfold Chronological.Arithmetic.budget; omega
    _ < 2 ^ 16 * (2 ^ w * 2 ^ w) := Nat.mul_lt_mul_of_pos_right (by decide) (hz.trans hzz)
    _ = 2 ^ (2 * w + 16) := by rw [show 2 * w + 16 = w + w + 16 by omega, pow_add, pow_add]; ring

/-- **The bucket machine runs on the port tape.** On the border grid, a machine that evaluates
the bucket factors halts within `n ^ 20` steps on the bucket lead of a cursor-zero position
followed by its four ports side by side, and outputs the clock's tensor at the position. -/
private theorem run_of_border_bounds {tapes : ℕ} {Q : Type} {threshold n h low t k w : ℕ}
    {tm : MultiTapeTM tapes Bool Q} (verified : VerifiesOldBucket threshold tm)
    (profile : BorderBucketBounds n h low k w) (ready : threshold ≤ n)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (start : PublicWiring.Row 115 k) (pos : Position h) (hv : pos.1.val = 0)
    (bits : Butterfly.Arc h → Port h low 115 k w → Bool)
    (fields : Fin 4 → BitString (inputPortSize h low 115 k w))
    (reads : ∀ i j, fields i j = bits (packetArc pos i) ((ordinalEquiv h low _).symm j)) :
    let last := tm.runFrom (tm.initCfg (bucketLead h low t k w advice start pos ++
      List.ofFn (BitString.blocksEquiv.symm fields))) (n ^ 20)
    last.Halted ∧ last.output = encNat ((physicalNetwork (literals h low t advice)
      (length_literals advice cover) cmp control alu P start BucketTerminal.haltOne).tensor pos
        bits) := by
  let D := inputPortSize h low 115 k w
  let slice := Clock.bucketAdvice h low t advice pos.2
  let zero q : Data q := ⟨fun _ => 0, fun _ => 0⟩
  let head := (BucketVerifier.initial (instructionArea h low 115 k w slice.length (P).length) pos
    low t 115 k inputBase (inputFixed h low 115 k w) (inputClip h low 115 k w) advice (fun _ => 0)
    (zero 262) (zero 528) (zero 235) (zero 79)).regs
  let frame := (historyRawFrame h low head start slice P (portCut D),
    List.ofFn (BitString.blocksEquiv.symm fields))
  let m := 2 * w + 16
  have hWide : Fits m (32 * 2 ^ w) := calc
    _ < 64 * 2 ^ w := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
    _ = 2 ^ (w + 6) := by rw [Nat.pow_add]; ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp only [m]; omega)
  have := profile.geometry.le; have := profile.inputBase_le; have := profile.programLength
  have := profile.cells; have := profile.ticks; have := profile.wordWidth
  have := profile.clockWidth
  have arity : 117 ≤ 2 ^ w := (by decide : 117 ≤ inputBase).trans profile.inputBase_le
  have hClip : inputClip h low 115 k w + slice.length * w ≤ inputBase + 6 * D :=
    inputClip_add_bucketAdvice_le advice pos.2
  have hFrame : (frameWords frame).length + 1 ≤ inputBase + 6 * D + 4 * (P).length := by
    rw [historyRawFrame_length]
    exact Nat.add_le_add_right hClip _
  have hHead : ∀ i, Fits m (head i) :=
    profile.bucketHead_fits pos advice cover _
      (by dsimp only [instructionArea]; fits) (by dsimp only [instructionArea]; fits) _
      (fun _ => Nat.two_pow_pos _) (fun _ => Nat.two_pow_pos _) (fun _ => Nat.two_pow_pos _)
      (fun _ => Nat.two_pow_pos _)
  have hBus : Fits m (2 ^ k) := hWide.of_le
    ((Nat.pow_le_pow_right (by decide) profile.busWidth).trans (by rw [Nat.pow_add]; omega))
  have run := verified (m := m) n pos hv cmp control alu P advice cover dense start (zero 262)
    (zero 528) (zero 235) (zero 79) bits (portCut D) (BitString.blocksEquiv.symm fields)
    (fun i j => (read_portCut fields i j).trans (reads i j)) ready
    (by change Fits m (inputBase + 4 * D + 2 * (h + low)); fits) (by omega)
    (hWide.of_le (hFrame.trans (by omega))) hHead
    (by fits) hBus (budget_fits w)
    profile.opcodes (Nat.le_of_succ_le (hFrame.trans profile.cells))
    ((PhysicalBucket.ticks_le pos.2 low t 115 k w).trans (by omega)) (by omega) (by omega)
  have request : requestEncoding (m, PhysicalBucket.ticks pos.2 low t 115 k w, frame) =
      bucketLead h low t k w advice start pos ++ List.ofFn (BitString.blocksEquiv.symm fields) := by
    simp only [requestEncoding, encProd_apply, framedInput, bucketLead, List.append_assoc]
    rfl
  rw [← request]
  exact run

/-- **The bucket request on the four ports checks the bucket factor.** Let `tm` evaluate the
bucket factors from `threshold ≤ n` on, and let `v` be a position at cursor zero with a padded
assignment `words`. Let the advice rows be numbered in order and, with the `t` clock ticks, take
at most the `2 ^ (h + low)` rows of the clock, and let the border grid `BorderBucketBounds` hold at
`n`. Then the bucket verifier `tm`, run for `n ^ 20` steps, accepts the bucket lead of `v`
followed by its four ports exactly when the tensor of the physical clock of the linked program,
with the halting terminal test and on the padded level, is one at `v`. This holds over every
nontrivial commutative semiring. -/
theorem portBucket_accepts {tapes : ℕ} {Q : Type} [Fintype Q] (e : Q ↪ ℕ)
    {tm : MultiTapeTM tapes Bool Q} {threshold n h d low t k w : ℕ} {K : Type*}
    [CommSemiring K] [Nontrivial K] (bucket : VerifiesOldBucket threshold tm) (relay : Desc)
    (hh : 2 ≤ h) (hd : 2 ≤ d)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (start : PublicWiring.Row 115 k) (v : Position h) (hv : v.1.val = 0)
    (words : (a : BinaryLane.Arc h d h) →
      BitString (paddedButterflyWidth (inputPortSize h low 115 k w) a))
    (profile : BorderBucketBounds n h low k w) (ready : threshold ≤ n) :
    requestAccepts (desc e eBit tm) relay (n ^ 20)
        (false, bucketLead h low t k w advice start v ++
          List.ofFn (BitString.blocksEquiv.symm (paddedPorts hd words v))) = true ↔
      (paddedButterflyNetwork hh hd (ordinalEquiv h low _)
        (Neighbors.mask (physicalSchedule h low 115 k w)) (fun _ _ => true)
        (FreeInput.localFactor (physicalSchedule h low 115 k w)
          (physicalRows (literals h low t advice) (length_literals advice cover).le start)
          (lastWeight (literals h low t advice).length (length_literals advice cover) start
            (fun x => (BucketTerminal.haltOne x : K)))
          (physicalFinish (t := t) (literals h low t advice).length cmp control alu P
            start))).tensor
        (numberedButterflyPosition h v) words = 1 := by
  let bits := readPaddedButterflyBits hd (ordinalEquiv h low _) words
  obtain ⟨halt, out⟩ := run_of_border_bounds bucket profile ready cmp control alu advice cover
    dense start v hv bits (paddedPorts hd words v) (paddedPorts_apply hd _ words v)
  obtain ⟨bit, hNat, hK⟩ := tensor_haltOne (R := K) (literals h low t advice)
    (length_literals advice cover) cmp control alu P start v bits
  rw [requestAccepts_desc_of_halted e tm _ relay _ _ rfl halt, decide_eq_true_eq, out,
    encNat.injective.eq_iff, paddedButterflyNetwork_tensor]
  change _ ↔ (physicalNetwork (literals h low t advice) (length_literals advice cover) cmp control
    alu P start (fun x => (BucketTerminal.haltOne x : K))).tensor v bits = 1
  rw [hNat, hK]
  cases bit <;> simp

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
