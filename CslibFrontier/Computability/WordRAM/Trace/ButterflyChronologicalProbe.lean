/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAction
import all CslibFrontier.Computability.WordRAM.Trace.EventOutput
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.FinCases

/-!
# Native formatting of chronological memory probes

One fixed word-RAM program formats the probe fields of an action packet. It
reduces the active address to the simulated width, copies the claimed read or
written value at that width, and produces the reserved zero read for operations
without a memory effect. The actual raw bit layout places this probe before the
job command.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Probe

open PublicControl

/-- Native probe address register. -/
abbrev address : Fin 12 := 9

/-- Native probe data register. -/
abbrev value : Fin 12 := 10

/-- Native probe write flag. -/
abbrev writeFlag : Fin 12 := 11

private abbrev statusReg : Fin 12 := 0
private abbrev modeReg : Fin 12 := 1
private abbrev argA : Fin 12 := 2
private abbrev argB : Fin 12 := 3
private abbrev argC : Fin 12 := 4
private abbrev span : Fin 12 := 5
private abbrev zero : Fin 12 := 6
private abbrev loadMode : Fin 12 := 7
private abbrev storeMode : Fin 12 := 8

private def readCode : Code .exact 12 :=
  ram_exact[writeFlag ← #0; address ← argB % span; value ← argC % span]

private def writeCode : Code .exact 12 :=
  ram_exact[writeFlag ← #1; address ← argA % span; value ← argB % span]

private def idle : Code .exact 12 :=
  ram_exact[writeFlag ← #0; address ← span; value ← #0]

/-- Form one probe from the preceding status and the four action words. -/
def code : Code .exact 12 :=
  .branch (.eq statusReg zero)
    (.branch (.eq modeReg loadMode) readCode (.branch (.eq modeReg storeMode) writeCode idle)) idle

/-- Initialize the immutable packet words and the simulated address bound. -/
@[expose] def initial (w status : ℕ) (packet : Packet) (mem : ℕ → ℕ) : Data 12 :=
  ⟨![status, packet.mode, packet.a, packet.b, packet.c, 2 ^ w, 0, 6, 8, 0, 0, 0], mem⟩

/-- The result registers may be arbitrary before formatting. -/
@[expose] def Ready (w status : ℕ) (packet : Packet) (x : Data 12) : Prop :=
  ∀ j : Fin 12, j.val < 9 → x.regs j = (initial w status packet x.mem).regs j

/-- Read back the native probe type from the result registers. -/
@[expose] def output (x : Data 12) : WordRAM.Probe :=
  if x.regs writeFlag = 1 then .write (x.regs address) (x.regs value)
  else .read (x.regs address) (x.regs value)

/-- Expected read, write or idle probe, using the public trace's exact word bounds. -/
def expected (w status : ℕ) (packet : Packet) : WordRAM.Probe :=
  let mode := if status = 0 then packet.mode else 0
  if mode = 6 then .read (packet.b % 2 ^ w) (packet.c % 2 ^ w)
  else if mode = 8 then .write (packet.a % 2 ^ w) (packet.b % 2 ^ w)
  else EventOutput.idleProbe w

/-- The program formats the actual probe fields within ten ticks, with the full
memory frame and a canonical Boolean tag on all inputs. -/
theorem exec_from {w m status : ℕ} (packet : Packet) (x : Data 12) (H : Ready w status packet x)
    (wide : Fits m (2 ^ w)) :
    ∃ y, ExecWithin m code x y 10 ∧ y.mem = x.mem ∧ y.regs writeFlag ≤ 1 ∧
      output y = expected w status packet := by
  unfold Ready at H
  have hp := Nat.two_pow_pos w
  have hOne := wide.of_le hp
  have hf (n : ℕ) : Fits m (n % 2 ^ w) := (Nat.mod_lt n hp).trans wide
  wram_exec (disch := first | decide | fits | omega) [code, readCode, writeCode, idle, H,
    initial, Matrix.cons_val, statusReg, modeReg, argA, argB, argC, span, zero, loadMode,
    storeMode, hf, hp, hOne, fits_zero m]
  all_goals
    wram_simp [output]
    clear H hf
    simp_all [expected, EventOutput.idleProbe]

/-- The high-bit-first probe encoding underlying the raw event field. -/
def bits (w : ℕ) (p : WordRAM.Probe) : BitString (EventOutput.probeWidth w) :=
  WordRAM.Probe.probeBits p.isWrite (Fin.ofNat (2 ^ (w + 1)) p.address) (Fin.ofNat (2 ^ w) p.value)

private theorem encoded_prefix (w : ℕ) (tag : Bool) (a v cmd : ℕ) :
    (EventOutput.encoded w tag a v cmd).take (EventOutput.probeWidth w) =
      List.ofFn
        (WordRAM.Probe.probeBits tag (Fin.ofNat (2 ^ (w + 1)) a) (Fin.ofNat (2 ^ w) v)) := by
  let raw := tag :: ((BitString.lowBits (w + 1) a).reverse ++ (BitString.lowBits w v).reverse)
  change (raw ++ BitString.lowBits 3 cmd).take _ = _
  rw [List.take_left' (by simp [raw, EventOutput.probeWidth])]
  unfold raw WordRAM.Probe.probeBits
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.ofFn_fin_append]
  rw [← EventOutput.highBits_list, ← EventOutput.highBits_list]
  simp only [Fin.val_ofNat, BitString.lowBits_mod_two_pow]

/-- The exact prefix of the chronological event is the native-format probe, in
the physical most-significant-bit-first tape order. -/
theorem format_prefix (w status : ℕ) (packet : Packet) :
    (EventOutput.format w status packet).take (EventOutput.probeWidth w) =
      List.ofFn (bits w (expected w status packet)) := by
  have hm (n v : ℕ) : Fin.ofNat (2 ^ n) (v % 2 ^ n) = Fin.ofNat (2 ^ n) v :=
    Fin.ext (by simp only [Fin.val_ofNat, Nat.mod_mod])
  dsimp only [EventOutput.format, expected]
  split_ifs <;>
    simp only [encoded_prefix, bits, WordRAM.Probe.isWrite, WordRAM.Probe.address,
      WordRAM.Probe.value, EventOutput.idleProbe, hm]

namespace Check

private abbrev index : Fin 14 := 0
private abbrev limit : Fin 14 := 1
private abbrev afterAddress : Fin 14 := 2
private abbrev base : Fin 14 := 3
private abbrev isWrite : Fin 14 := 4
private abbrev a : Fin 14 := 5
private abbrev data : Fin 14 := 6
private abbrev zero : Fin 14 := 7
private abbrev one : Fin 14 := 8
private abbrev shift : Fin 14 := 9
private abbrev want : Fin 14 := 10
private abbrev got : Fin 14 := 11

/-- Boolean conjunction over the probe bits read so far. -/
abbrev verdict : Fin 14 := 12

private def digit (stop word : Fin 14) : Code .exact 14 :=
  ram_exact[shift ← stop - one; shift ← shift - index;
    want ← word >>> shift; want ← want &&& one]

private def reference : Code .exact 14 :=
  .branch (.eq index zero) (.op (.copy want isWrite))
    (.branch (.lt index afterAddress) (digit afterAddress a) (digit limit data))

private def body : Code .exact 14 :=
  .seq (ram_exact[got ← base + index; got ← *got]) <|
  .seq reference <|
  .seq (.branch (.eq got want) (.op (.copy verdict verdict)) (.op (.const verdict 0)))
    (.op (.exactBin .add index index one))

/-- The native comparator checks the raw tag, high-bit-first address, and word bits. -/
def code : Code .exact 14 := .loop (.lt index limit) body

private def geometry (w atProbe : ℕ) (mem : ℕ → ℕ) : Data 14 :=
  ⟨![0, EventOutput.probeWidth w, w + 2, atProbe, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], mem⟩

/-- The physical bit range and independently computed probe words. -/
def initial (w atProbe : ℕ) (tag : Bool) (addr payload : ℕ) (mem : ℕ → ℕ) : Data 14 :=
  (((geometry w atProbe mem).set isWrite tag.toNat).set a addr).set data payload

private def expectedBit (w : ℕ) (tag : Bool) (addr payload i : ℕ) : ℕ :=
  if i = 0 then tag.toNat
  else if i < w + 2 then (addr.testBit (w + 1 - i)).toNat
  else (payload.testBit (w + 1 + w - i)).toNat

private theorem expectedBit_eq (w : ℕ) (tag : Bool) (addr : Fin (2 ^ (w + 1)))
    (payload : Fin (2 ^ w)) (i : Fin (EventOutput.probeWidth w)) :
    expectedBit w tag addr payload i.val = (WordRAM.Probe.probeBits tag addr payload i).toNat := by
  refine Fin.cases ?_ (fun k => Fin.addCases (fun j => ?_) (fun j => ?_) k) i
  · simp only [expectedBit, Fin.val_zero, ↓reduceIte, WordRAM.Probe.probeBits, Fin.cons_zero]
  · simp only [expectedBit, Fin.val_succ, Fin.val_castAdd, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, show j.val + 1 < w + 2 by omega, WordRAM.Probe.probeBits,
      Fin.cons_succ, Fin.append_left, BitString.highBits_apply_testBit addr.isLt, Fin.val_rev]
  · simp only [expectedBit, Fin.val_succ, Fin.val_natAdd, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, show ¬ w + 1 + j.val + 1 < w + 2 by omega, WordRAM.Probe.probeBits,
      Fin.cons_succ, Fin.append_right, BitString.highBits_apply_testBit payload.isLt, Fin.val_rev,
      show w + 1 + w - (w + 1 + j.val + 1) = w - (j.val + 1) by omega]

private def Fixed (w atProbe : ℕ) (tag : Bool) (addr payload : ℕ) (x : Data 14) :=
  ∀ j : Fin 14, 1 ≤ j.val → j.val ≤ 8 →
    x.regs j = (initial w atProbe tag addr payload x.mem).regs j

private theorem frame : ∀ j : Fin 14, 1 ≤ j.val → j.val ≤ 8 → body.Preserves j := by
  intro j h1 h8
  fin_cases j <;> first | contradiction | decide

private theorem step {m w atProbe n addr payload : ℕ} {tag : Bool} (x : Data 14)
    (fixed : Fixed w atProbe tag addr payload x) (hx : x.regs index = n)
    (hn : n < EventOutput.probeWidth w) (hr : Fits m (atProbe + EventOutput.probeWidth w))
    (ha : Fits m addr) (hv : Fits m payload) :
    ∃ y, ExecWithin m body x y 14 ∧ y.mem = x.mem ∧ y.regs index = n + 1 ∧
      y.regs verdict = if x.mem (atProbe + n) = expectedBit w tag addr payload n then
        x.regs verdict else 0 := by
  have arg (j : Fin 14) (h₁ : 1 ≤ j.val := by decide) (h₂ : j.val ≤ 8 := by decide) :
      x.regs j = (initial w atProbe tag addr payload x.mem).regs j := fixed j h₁ h₂
  have width_eq : EventOutput.probeWidth w = w + 1 + w + 1 := rfl
  have hfit (i : ℕ) (hi : i ≤ EventOutput.probeWidth w) : Fits m i := hr.of_le (by omega)
  have hAdr := hr.of_le (Nat.add_le_add_left hn.le atProbe)
  have hN := hfit (n + 1) (by omega)
  have hShift (word t : ℕ) (h : Fits m word) : Fits m (word >>> t) :=
    h.of_le (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self ..)
  have low (word t : ℕ) : (word >>> t) &&& 1 = (word.testBit t).toNat := by
    rw [Nat.and_one_is_mod, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  have hTest (word t : ℕ) : Fits m (word.testBit t).toNat :=
    hfit _ (by have := Bool.toNat_le (word.testBit t); omega)
  by_cases h0 : n = 0
  · wram_exec [body, reference, show x.regs index = 0 from hx.trans h0,
      show x.regs base = atProbe from arg base, show x.regs isWrite = tag.toNat from arg isWrite,
      show x.regs zero = 0 from arg zero, show x.regs one = 1 from arg one,
      hr.of_le (Nat.le_add_right ..), hfit 1 (by omega), fits_zero m] <;>
      wram_simp [expectedBit, h0, Nat.add_zero, hc]
  · by_cases hb : n < w + 2
    · have hNorm : w + 2 - 1 = w + 1 := by omega
      wram_exec [body, reference, digit, hx, show x.regs afterAddress = w + 2 from arg afterAddress,
        show x.regs base = atProbe from arg base, show x.regs a = addr from arg a,
        show x.regs zero = 0 from arg zero, show x.regs one = 1 from arg one, hAdr, hN, h0, hb,
        show n ≤ w + 1 by omega, hfit (w + 1) (by omega), hfit (w + 1 - n) (by omega),
        hShift addr (w + 1 - n) ha, hNorm, hTest, low, fits_zero m] <;>
        wram_simp [expectedBit, h0, hb, hc]
    · wram_exec [body, reference, digit, hx,
        show x.regs limit = EventOutput.probeWidth w from arg limit,
        show x.regs afterAddress = w + 2 from arg afterAddress,
        show x.regs base = atProbe from arg base, show x.regs data = payload from arg data,
        show x.regs zero = 0 from arg zero, show x.regs one = 1 from arg one, hAdr, hN, h0, hb,
        show n ≤ w + 1 + w by omega, hfit (w + 1 + w) (by omega), hfit (w + 1 + w - n) (by omega),
        hShift payload (w + 1 + w - n) hv, hTest, low, fits_zero m] <;>
        wram_simp [expectedBit, h0, hb, hc]

/-- The scan checks an entire occupied probe field in linear time. It leaves the
packet and every other cell untouched. -/
theorem exec {m w : ℕ} (atProbe : ℕ) (tag : Bool) (addr : Fin (2 ^ (w + 1)))
    (payload : Fin (2 ^ w)) (mem : ℕ → ℕ) (room : Fits m (atProbe + EventOutput.probeWidth w))
    (ha : Fits m addr.val) (hv : Fits m payload.val) :
    ∃ y, ExecWithin m code (initial w atProbe tag addr payload mem) y
        (16 * EventOutput.probeWidth w + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        ∀ i : Fin (EventOutput.probeWidth w),
          mem (atProbe + i.val) = (WordRAM.Probe.probeBits tag addr payload i).toNat) := by
  obtain ⟨y, run, hm, hb, hak⟩ := BucketCopies.check_all
    (index := index) (limit := limit) (verdict := verdict) (body := body) (ticks := 14)
    (count := EventOutput.probeWidth w) (Fixed w atProbe tag addr payload)
    (fun m i => m (atProbe + i) = expectedBit w tag addr payload i)
    (initial w atProbe tag addr payload mem) (fun _ _ _ => rfl) rfl rfl
    (fun _ h => h limit (by decide) (by decide))
    (fun fixed hz j l u => (hz.regs_eq (frame j l u)).trans (fixed j l u))
    (fun q fixed hi => step q fixed rfl hi room ha hv)
  refine ⟨y, run, hm, hb, hak.trans ?_⟩
  constructor
  · exact fun h i => (h i.val i.isLt).trans (expectedBit_eq w tag addr payload i)
  · exact fun h i hi => (h ⟨i, hi⟩).trans (expectedBit_eq w tag addr payload ⟨i, hi⟩).symm

end Check

namespace Verify

open Layers Clock

private abbrev formatter : Fin 12 → Fin 26 := Fin.castAdd 14
private abbrev scanner : Fin 14 → Fin 26 := Fin.natAdd 12

private def pass : Code .exact 26 :=
  .seq (.op (.copy (scanner Check.isWrite) (formatter writeFlag))) <|
    .seq (.op (.copy (scanner Check.a) (formatter address)))
      (.op (.copy (scanner Check.data) (formatter value)))

/-- Compute the probe and check it against the adjacent raw bit cells. -/
def code : Code .exact 26 := .seq (Probe.code.rename formatter) <|
  .seq pass (Check.code.rename scanner)

/-- The packet and address are live; the expected probe is produced by the program. -/
def initial (w atProbe status : ℕ) (packet : Packet) (mem : ℕ → ℕ) : Data 26 :=
  BucketLaunch.pair (Probe.initial w status packet mem) (Check.geometry w atProbe mem)

/-- Register initialization preserves the input memory. -/
@[simp] theorem initial_mem (w atProbe status : ℕ) (packet : Packet) (mem : ℕ → ℕ) :
    (initial w atProbe status packet mem).mem = mem := by
  rw [initial]
  rfl

/-- Single verdict of the formatted probe comparison. -/
abbrev verdict : Fin 26 := Fin.natAdd 12 Check.verdict

private theorem expected_bounds (w status : ℕ) (packet : Packet) :
    (expected w status packet).address ≤ 2 ^ w ∧ (expected w status packet).value < 2 ^ w := by
  have hp := Nat.two_pow_pos w
  dsimp only [expected]
  split_ifs <;> simp [WordRAM.Probe.address, WordRAM.Probe.value, EventOutput.idleProbe,
    hp, Nat.mod_lt _ hp, (Nat.mod_lt _ hp).le]

/-- Formatting and all raw bit comparisons run on one shared dirty memory, in
linear time at the simulated word width. -/
theorem exec {m w : ℕ} (atProbe status : ℕ) (packet : Packet) (mem : ℕ → ℕ)
    (wide : Fits m (2 ^ w)) (room : Fits m (atProbe + EventOutput.probeWidth w)) :
    ∃ y, ExecWithin m code (initial w atProbe status packet mem) y
        (16 * EventOutput.probeWidth w + 15) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        ∀ i : Fin (EventOutput.probeWidth w),
          mem (atProbe + i.val) = (bits w (expected w status packet) i).toNat) := by
  let x := initial w atProbe status packet mem
  let p := expected w status packet
  have hi : formatter.Injective := Fin.castAdd_injective _ _
  have hj : scanner.Injective := Fin.natAdd_injective _ _
  have disj (i : Fin 12) (j : Fin 14) : formatter i ≠ scanner j := fun h => by
    have := congrArg Fin.val h; dsimp [formatter, scanner] at this; omega
  have view : x.comap formatter = Probe.initial w status packet mem :=
    Data.ext (funext fun j => by simp [x, initial, BucketLaunch.pair]) rfl
  obtain ⟨a, ha, ham, hbit, ho⟩ :=
    exec_from packet (Probe.initial w status packet mem) (fun _ _ => rfl) wide
  have ⟨hA, hV, hT⟩ : a.regs address = p.address ∧ a.regs value = p.value ∧
      a.regs writeFlag = p.isWrite.toNat := by
    change output a = p at ho; unfold output at ho
    split_ifs at ho with h <;> rw [← ho] <;>
      exact ⟨rfl, rfl, by
        simp only [WordRAM.Probe.isWrite, Bool.toNat_true, Bool.toNat_false]; omega⟩
  let b := a.extend formatter x
  have runB : ExecWithin m (Probe.code.rename formatter) x b 10 := (view.symm ▸ ha).rename hi
  have ba : b.regs (formatter address) = p.address :=
    (Data.extend_regs_of_eq hi a x _ _ rfl).trans hA
  have bv : b.regs (formatter value) = p.value :=
    (Data.extend_regs_of_eq hi a x _ _ rfl).trans hV
  have bt : b.regs (formatter writeFlag) = p.isWrite.toNat :=
    (Data.extend_regs_of_eq hi a x _ _ rfl).trans hT
  let c := ((b.set (scanner Check.isWrite) p.isWrite.toNat).set
    (scanner Check.a) p.address).set (scanner Check.data) p.value
  have runC : ExecWithin m pass b c 3 := by apply WP.execWithin; wram_exec [pass, ba, bv, bt]; rfl
  have keep : b.comap scanner = Check.geometry w atProbe mem :=
    Data.ext (funext fun j => by
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _ (fun i => disj i j)]
      simp only [x, initial, BucketLaunch.pair, Fin.addCases_right]) ham
  have readback : c.comap scanner = Check.initial w atProbe p.isWrite p.address p.value mem := by
    dsimp only [c]
    rw [Data.comap_set hj, Data.comap_set hj, Data.comap_set hj, keep, Check.initial]
  obtain ⟨hAddr, hPayload⟩ : p.address ≤ 2 ^ w ∧ p.value < 2 ^ w :=
    expected_bounds w status packet
  have ha' : p.address < 2 ^ (w + 1) := by rw [pow_succ]; have := Nat.two_pow_pos w; omega
  let ad : Fin (2 ^ (w + 1)) := ⟨p.address, ha'⟩
  let vl : Fin (2 ^ w) := ⟨p.value, hPayload⟩
  obtain ⟨d, hd, hdm, hdb, hdv⟩ :=
    Check.exec atProbe p.isWrite ad vl mem room (wide.of_le hAddr) (wide.of_le hPayload.le)
  let y := d.extend scanner c
  have runY : ExecWithin m (Check.code.rename scanner) c y
      (16 * EventOutput.probeWidth w + 2) := (readback.symm ▸ hd).rename hj
  have hy : y.regs verdict = d.regs Check.verdict := Data.extend_regs_of_eq hj d c _ _ rfl
  have he : bits w p = WordRAM.Probe.probeBits p.isWrite ad vl := by
    unfold bits
    rw [show Fin.ofNat (2 ^ (w + 1)) p.address = ad from
        Fin.ext (by simp [ad, Nat.mod_eq_of_lt ha']),
      show Fin.ofNat (2 ^ w) p.value = vl from
        Fin.ext (by simp [vl, Nat.mod_eq_of_lt hPayload])]
  exact ⟨y, (runB.seq (runC.seq runY)).mono (by omega), hdm, hy ▸ hdb, by rw [hy, hdv, he]⟩

/-- The native probe test reads the exact prefix of the occupied terminal event,
with a single clock and full memory preservation. -/
theorem physical_exec {h low r k w base m : ℕ} (v : Position h) (o : Offset low)
    (fixedAt pre ticks status : ℕ) (packet : Packet) (mem : ℕ → ℕ)
    (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let exit := Butterfly.selected mask v.1 out
    let put := (r + 2) * k + (w + 1)
    let tick : BitString (tickWidth r k w) := fun b =>
      exit (.inl (Fin.last ((h + low) * (h + low)), o, Fin.castAdd (memoryWidth h low w) b))
    let probeAt := L.current o.val + put
    Fits m (2 ^ w) → Fits m (probeAt + EventOutput.probeWidth w) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      ∃ y, ExecWithin m code (initial w probeAt status packet mem) y
          (16 * EventOutput.probeWidth w + 15) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
          (List.ofFn (eventPart tick)).take (EventOutput.probeWidth w) =
            (EventOutput.format w status packet).take (EventOutput.probeWidth w)) := by
  intro L P mask exit put tick probeAt wide room ho
  let raw := eventPart tick ∘ Fin.castAdd 3
  have read (i : Fin (EventOutput.probeWidth w)) : mem (probeAt + i.val) = (raw i).toNat := by
    let b : Fin L.stride := Fin.castAdd (memoryWidth h low w) (Fin.natAdd put (Fin.castAdd 3 i))
    have hb := Chronological.current_read (base := base) v fixedAt pre ticks mem out ho o b
    simpa only [b, L, probeAt, raw, eventPart, tick, exit, mask, Function.comp_apply,
      Fin.val_castAdd, Fin.val_natAdd, Nat.add_assoc] using hb
  obtain ⟨y, hy, hm, hb, hv⟩ := exec probeAt status packet mem wide room
  refine ⟨y, hy, hm, hb, hv.trans ?_⟩
  have ht : (List.ofFn (eventPart tick)).take (EventOutput.probeWidth w) = List.ofFn raw :=
    List.ext_getElem
      (by simp only [List.length_take, List.length_ofFn, EventOutput.outputWidth,
        Nat.min_eq_left (Nat.le_add_right _ 3)])
      fun i hi _ => by
        simp only [List.getElem_take, List.getElem_ofFn, raw, Function.comp_apply, Fin.castAdd_mk]
  rw [ht, format_prefix, List.ofFn_inj]
  have inj : Function.Injective Bool.toNat := fun a b => by cases a <;> cases b <;> decide
  simp only [read, inj.eq_iff, funext_iff]

end Verify

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Probe
