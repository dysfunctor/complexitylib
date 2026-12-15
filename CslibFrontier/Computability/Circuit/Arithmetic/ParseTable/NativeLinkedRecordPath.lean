/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordPath
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordClock
public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords.Continuation
public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords.PackedGraph

/-!
# One native coefficient path for the linked processor rectangle

The program first draws each linked bit and writes it in both processor positions. It then
reuses the consumed endpoint tape area for its native parse-certificate array. The final
coefficient count is a single count of completed public slots, with no outer linker sum.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.GuessFrame Cslib.Probability NativeVerifier
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler LinkerWords

open scoped Nat

private def tailCode : Code .exact 105 := PackedWords.checked NativeVerifier.code
private abbrev tailOut : Fin 105 := PackedWords.checkedOut (13 : Fin 97)

/-- The fixed native program draws both the actual links and the raw parse certificates. -/
def program : WordRAM.Program .exact 115 := (linked tailCode).program (linkedOut tailOut)

private def tailInput (w s n k p : ℕ) (mem : ℕ → ℕ) : Data 105 :=
  PackedWords.checkedInput w 0 (p * k * 6)
    (NativeVerifier.initial (packedLayout s n k p) s n k p mem)

/-- Initialize the coefficient checker, raw word generator and linker registers all at once. -/
def start (w s n k p links src : ℕ) (mem : ℕ → ℕ) : Data 115 :=
  linkedInput src links (packedLayout s n k p).wires n (tailInput w s n k p mem)

/-- Link generation adds a single linear pass over the physical matching tape. -/
@[expose] def pathTicks (w s n k p links : ℕ) : ℕ :=
  LinkerWords.ticks links + NativeVerifier.pathTicks w s n k p

/-- A well-formed matching uses at most one link per two physical slots. -/
theorem links_le {p n links : ℕ} (D : Diagram p n links) : links * 2 ≤ p * n := by
  have h := Fintype.card_le_of_injective D.endpoint D.endpoint.injective
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

/-- The linker tape fits in the as yet unguessed certificate interval. -/
theorem endpoint_tape_le {p n links : ℕ} (D : Diagram p n links) (hn : 0 < n) :
    4 * links ≤ p * (2 * n - 1) * 6 := by
  have h := links_le D
  have hh := Nat.mul_le_mul_left p (show 2 * n ≤ (2 * n - 1) * 6 by omega)
  rw [Nat.mul_assoc]
  rw [show p * (2 * n) = 2 * (p * n) by ring] at hh
  omega

/-- The complete process remains linear in the processor positions, with a fixed
polynomial in word width and a separate dense parameter cost. -/
theorem pathTicks_parse_le {p n links : ℕ} (D : Diagram p n links) (w s : ℕ) (hn : 0 < n) :
    pathTicks w s n (2 * n - 1) p links ≤
      p * n * (84 * w + 408) + 14 * counterSpan (n * 2) s n + 21 := by
  have hr := NativeVerifier.pathTicks_parse_le w s n p hn
  have hlink := Nat.mul_le_mul_left 10 (links_le D)
  rw [show p * n * (84 * w + 408) = p * n * (84 * w + 398) + 10 * (p * n) by ring]
  unfold pathTicks LinkerWords.ticks
  omega

/-- The unweighted count of one native program on canonical public slots. -/
@[expose] noncomputable def traceCount (w s n k p links src clock : ℕ) (mem : ℕ → ℕ)
    (wanted : Bool) : ℕ :=
  ∑ slots : Fin clock → Cslib.WordRAM.RegisterTrace.BinaryChoice.Slot w,
    (replay w program clock slots (.running ⟨0, start w s n k p links src mem⟩)).elim 0
      (fun c => if c.accepts = wanted then 1 else 0)

private theorem tailInput_replace_mem (w s n k p : ℕ) (mem mem' : ℕ → ℕ) :
    (⟨(tailInput w s n k p mem).regs, mem'⟩ : Data 105) = tailInput w s n k p mem' := by
  have h := congrArg Data.regs (NativeVerifier.initial_replace_mem (packedLayout s n k p)
    s n k p mem mem')
  apply Data.ext
  · simp only [tailInput, PackedWords.checkedInput, PackedWords.initial]
    change (NativeVerifier.initial (packedLayout s n k p) s n k p mem).regs =
      (NativeVerifier.initial (packedLayout s n k p) s n k p mem').regs at h
    rw [h]
  · rfl

/-- Initializing the linker and verifier preserves the supplied memory. -/
theorem start_mem (w s n k p links src : ℕ) (mem : ℕ → ℕ) :
    (start w s n k p links src mem).mem = mem := by
  rfl

/-- The public linker and verifier registers are independent of the initial memory. -/
theorem start_replace_mem (w s n k p links src : ℕ) (mem mem' : ℕ → ℕ) :
    (⟨(start w s n k p links src mem).regs, mem'⟩ : Data 115) =
      start w s n k p links src mem' := by
  unfold start
  rw [← tailInput_replace_mem w s n k p mem mem']
  rfl

private theorem wire_end_fit {w s n k p : ℕ} (h : Fits w (space s n k p)) :
    Fits w ((packedLayout s n k p).wires + p * n) :=
  h.of_le (packedLayout_query_le_space s n k p)

/-- The dense query remains available to later stages, as does memory above the workspace. -/
def framed (s n k p a : ℕ) : Prop :=
  let L := packedLayout s n k p
  (L.query ≤ a ∧ a < L.leaves) ∨ space s n k p ≤ a

private theorem framed.query_le {s n k p a : ℕ} (ha : framed s n k p a) :
    (packedLayout s n k p).query ≤ a :=
  ha.elim And.left (fun high => (packedLayout_query_le_space s n k p).trans high)

private theorem tailInput_bounded {w s n k p : ℕ} (ν : Param (n * 2) s n →₀ ℕ)
    (mem : ℕ → ℕ) (hp : Fits w p) (hc : Fits w (space s n k p))
    (hstride : Fits w (6 * (k + 1))) (hq : ∀ a, Fits w (ν a)) (hmem : ∀ j, Fits w (mem j)) :
    (tailInput w s n k p mem).Bounded w := by
  let blank : RawCertificate p k w := fun _ _ _ _ => false
  let words : Fin p → Fin n → Bool := fun _ _ => false
  let old := inputMemory (rawWords blank) words ν
  have h := initial_bounded blank words ν hp hc hstride hq
  have hr := congrArg Data.regs
    (NativeVerifier.initial_replace_mem (packedLayout s n k p) s n k p old mem)
  have hb : (NativeVerifier.initial (packedLayout s n k p) s n k p mem).Bounded w := by
    refine ⟨fun i => ?_, hmem⟩
    have hi := congrFun hr i
    exact hi ▸ h.1 i
  exact PackedWords.checkedInput_bounded _ hb (records_fit hc) (hstride.of_le (by omega))

/-- When the endpoint tape precedes the wires, the verifier's workspace and stride
bounds cover the linked initial registers as well. -/
theorem start_bounded {w s n k p : ℕ} (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ)
    (src links : ℕ) (hp : Fits w p) (hc : Fits w (space s n k p))
    (hstride : Fits w (6 * (k + 1))) (hn : Fits w n) (hq : ∀ a, Fits w (ν a))
    (hmem : ∀ j, Fits w (mem j)) (hsep : src + 4 * links ≤ (packedLayout s n k p).wires) :
    (start w s n k p links src mem).Bounded w :=
  linkedInput_bounded src _ _ hsep (wire_end_fit hc) hn (hstride.of_le (by omega))
    (tailInput_bounded ν mem hp hc hstride hq hmem)

open Classical in
private theorem suffix_exec {w s n k p : ℕ} {ι : Type}
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ) {before : ℕ → ℕ}
    (words : Fin p → Fin n → Bool) (endpoint : ι → LinkerWords.Slot p n)
    (hn : Fits w n) (hs : Fits w s) (hp : Fits w p) (hc : Fits w (space s n k p))
    (hwire : ∀ i j, before (address (packedLayout s n k p).wires (i, j)) = (words i j).toNat)
    (hkeep : ∀ {a}, a ∉ Set.range (address (packedLayout s n k p).wires ∘ endpoint) →
      before a = mem a)
    (hquery : ∀ a, mem ((packedLayout s n k p).query + (counterIndex (n * 2) s n a).val) = ν a) :
    let x : Data 105 := ⟨(tailInput w s n k p mem).regs, before⟩
    ExecRandLaw w tailCode x
      (fun y => y.regs tailOut ≤ 1 ∧ ∀ j, framed s n k p j → y.mem j = x.mem j)
      (PackedWords.ticks w (p * k * 6) + NativeVerifier.ticks s n k p) (w * (p * k * 6))
      (fun y => decide (y.regs tailOut = 1))
      ((PMF.uniformOfFintype (Fin (p * k * 6) → BitString w)).map fun z =>
        decide (Matches (rawWords (certificateEquiv p k w z)) words ν)) ∧
    AtDepth (w * (p * k * 6)) (codeComp w tailCode x) := by
  classical
  let L := packedLayout s n k p
  let x := NativeVerifier.initial L s n k p before
  let accepts (z : Fin (p * k * 6) → BitString w) :=
    decide (Matches (rawWords (certificateEquiv p k w z)) words ν)
  have hq (a : Param (n * 2) s n) :
      before (L.query + (counterIndex (n * 2) s n a).val) = ν a := by
    rw [hkeep ?_, hquery]
    rintro ⟨u, hu⟩
    exact (address_lt L.wires (endpoint u)).not_ge
      ((Nat.le_add_right L.query _).trans_eq hu.symm)
  have run (z : Fin (p * k * 6) → BitString w) : ∃ y,
      ExecWithin w NativeVerifier.code ⟨x.regs, PackedWords.install x.mem 0 z⟩ y
        (NativeVerifier.ticks s n k p) ∧ y.regs 13 = (accepts z).toNat ∧
      ∀ j, framed s n k p j → y.mem j = PackedWords.install x.mem 0 z j := by
    obtain ⟨y, check, verdict, frame⟩ := NativeVerifier.exec_installed (certificateEquiv p k w z)
      words ν before hp hc hn hs hwire hq
    simp only [installCertificate, Equiv.symm_apply_apply] at check frame
    exact ⟨y, check, verdict, fun j hj => frame j (hj.imp And.right id)⟩
  obtain ⟨hlaw, hd⟩ := PackedWords.checked_exec NativeVerifier.code (13 : Fin 97) w 0
    (p * k * 6) (NativeVerifier.ticks s n k p) x accepts (framed s n k p)
    (records_fit hc) (fun _ h => Or.inr
      ((Nat.zero_add _).le.trans ((Nat.le_add_right _ (p * n)).trans h.query_le))) run
  rw [tailInput_replace_mem w s n k p mem before]
  exact ⟨hlaw, hd⟩

open Classical in
/-- The combined native code draws exactly one bit per link and per certificate bit. It
preserves the dense query words and all memory above the packed reservation. -/
theorem exec {w s n k p links : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ) (src : ℕ)
    (hn : Fits w n) (hs : Fits w s) (hp : Fits w p) (hc : Fits w (space s n k p))
    (htape : EndpointTape D src mem) (hsep : src + 4 * links ≤ (packedLayout s n k p).wires)
    (hlit : LiteralTape D (packedLayout s n k p).wires mem)
    (hquery : ∀ a, mem ((packedLayout s n k p).query + (counterIndex (n * 2) s n a).val) = ν a) :
    let code := linked (PackedWords.checked NativeVerifier.code)
    let out := linkedOut (PackedWords.checkedOut (13 : Fin 97))
    let init := start w s n k p links src mem
    ExecRandLaw w code init
      (fun y => y.regs out ≤ 1 ∧ ∀ a, framed s n k p a → y.mem a = mem a)
      (LinkerWords.ticks links + (PackedWords.ticks w (p * k * 6) + NativeVerifier.ticks s n k p))
      (links + w * (p * k * 6)) (fun y => decide (y.regs out = 1))
      ((PMF.uniformOfFintype (BitString links)).bind fun bits =>
        (PMF.uniformOfFintype (Fin (p * k * 6) → BitString w)).map fun z =>
          decide (Matches (rawWords (certificateEquiv p k w z)) (word D bits) ν)) ∧
    AtDepth (links + w * (p * k * 6)) (codeComp w code init) := by
  refine linked_exec D tailCode tailOut w src (packedLayout s n k p).wires _ _ _
    (tailInput w s n k p mem) _ _ hsep (wire_end_fit hc) htape ?_ ?_
  · rintro a ha ⟨u, rfl⟩
    exact (address_lt _ (D.endpoint u)).not_ge ha.query_le
  · exact fun bits => suffix_exec ν mem (word D bits) D.endpoint hn hs hp hc
      (install_word D _ mem hlit bits) (install_unlinked D _ mem bits) hquery

/-- A linker that installs one distinct memory image for each bit assignment contributes one
completed path per assignment and raw certificate. Only the resulting wires and the preservation
of non-endpoint cells are used by the suffix. -/
theorem traceCount_eq_of_install {w s n k p links : ℕ} {ι : Type} {P : Data 10 → Prop}
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ) (src clock : ℕ)
    (word : BitString links → Fin p → Fin n → Bool) (endpoint : ι → LinkerWords.Slot p n)
    (frame : BitString links → ℕ → ℕ) (hinj : Function.Injective frame)
    (hp : Fits w p) (hc : Fits w (space s n k p)) (hstride : Fits w (6 * (k + 1)))
    (hs : Fits w s) (hn : Fits w n) (hq : ∀ a, Fits w (ν a)) (hmem : ∀ j, Fits w (mem j))
    (hsep : src + 4 * links ≤ (packedLayout s n k p).wires)
    (hquery : ∀ a, mem ((packedLayout s n k p).query + (counterIndex (n * 2) s n a).val) = ν a)
    (ht : pathTicks w s n k p links ≤ clock) (wanted : Bool) :
    let base := (packedLayout s n k p).wires
    let init := LinkerWords.initial src links base n mem
    (ExecRandLaw w LinkerWords.code init P (LinkerWords.ticks links) links (·.mem)
        ((PMF.uniformOfFintype (BitString links)).map frame) ∧
      AtDepth links (codeComp w LinkerWords.code init)) →
    (∀ bits i j, frame bits (address base (i, j)) = (word bits i j).toNat) →
    (∀ bits {a}, a ∉ Set.range (address base ∘ endpoint) → frame bits a = mem a) →
    traceCount w s n k p links src clock mem wanted = Nat.card
      {ab : BitString links × RawCertificate p k w //
        Matches (rawWords ab.2) (word ab.1) ν ↔ wanted = true} := by
  classical
  intro base init linker wires keep
  let e := certificateEquiv p k w
  let accept (bits : BitString links) (z : Fin (p * k * 6) → BitString w) :=
    decide (Matches (rawWords (e z)) (word bits) ν)
  have hcard : Fintype.card (Fin (p * k * 6) → BitString w) = 2 ^ (w * (p * k * 6)) := by
    rw [Fintype.card_fun, BitString.card, Fintype.card_fin, ← pow_mul]
  have bounded := start_bounded ν mem src links hp hc hstride hn hq hmem hsep
  have hh := count_of_install tailCode tailOut w src base
    (PackedWords.ticks w (p * k * 6) + NativeVerifier.ticks s n k p) (w * (p * k * 6))
    (w * (p * k * 6)) clock (tailInput w s n k p mem) accept hcard frame hinj linker bounded
    ((Nat.add_assoc ..).le.trans ht) (fun bits => by
      obtain ⟨he, hd⟩ := suffix_exec ν mem (word bits) endpoint hn hs hp hc
        (wires bits) (keep bits) hquery
      exact ⟨he.mono (fun _ h => h.1) le_rfl le_rfl, hd⟩) wanted
  unfold traceCount program start
  refine hh.trans (Nat.card_congr ?_)
  refine ((Equiv.refl _).prodCongr e).subtypeEquiv (fun z => ?_)
  cases wanted <;> simp [accept]

/-- Every completed native path is counted according to its joint linker and raw-record witness.
Both accepting and rejecting witnesses complete. The input carries the actual endpoint tape,
literal unpaired processor slots, and the dense query. -/
theorem traceCount_eq {w s n k p links : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ) (src clock : ℕ)
    (hp : Fits w p) (hc : Fits w (space s n k p)) (hstride : Fits w (6 * (k + 1)))
    (hs : Fits w s) (hn : Fits w n) (hq : ∀ a, Fits w (ν a)) (hmem : ∀ j, Fits w (mem j))
    (htape : EndpointTape D src mem) (hsep : src + 4 * links ≤ (packedLayout s n k p).wires)
    (hlit : LiteralTape D (packedLayout s n k p).wires mem)
    (hquery : ∀ a, mem ((packedLayout s n k p).query + (counterIndex (n * 2) s n a).val) = ν a)
    (ht : pathTicks w s n k p links ≤ clock) (wanted : Bool) :
    traceCount w s n k p links src clock mem wanted = Nat.card
      {ab : BitString links × RawCertificate p k w //
        Matches (rawWords ab.2) (word D ab.1) ν ↔ wanted = true} :=
  traceCount_eq_of_install ν mem src clock (word D) D.endpoint (install D _ mem)
    (install_injective D _ mem) hp hc hstride hs hn hq hmem hsep hquery ht wanted
    (LinkerWords.exec D w src _ mem hsep (wire_end_fit hc) htape)
    (install_word D _ mem hlit) (install_unlinked D _ mem)

/-- Coefficient extraction is one count of completed runs of the fixed linked program. -/
theorem coeff_eq_completed {w s n p links : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ) (src clock : ℕ)
    (hm : n * 2 ≤ 2 ^ w) (_hw : 1 < 2 ^ w) (hp : Fits w p)
    (hc : Fits w (space s n (2 * n - 1) p)) (hstride : Fits w (6 * ((2 * n - 1) + 1)))
    (hs : Fits w s) (hn : Fits w n) (hq : ∀ a, Fits w (ν a)) (hmem : ∀ j, Fits w (mem j))
    (htape : EndpointTape D src mem)
    (hsep : src + 4 * links ≤ (packedLayout s n (2 * n - 1) p).wires)
    (hlit : LiteralTape D (packedLayout s n (2 * n - 1) p).wires mem)
    (hquery : ∀ a, mem ((packedLayout s n (2 * n - 1) p).query +
      (counterIndex (n * 2) s n a).val) = ν a)
    (ht : pathTicks w s n (2 * n - 1) p links ≤ clock) :
    (wiringPolynomial s (word D)).coeff ν =
      (traceCount w s n (2 * n - 1) p links src clock mem true : ℤ) := by
  rw [traceCount_eq D ν mem src clock hp hc hstride hs hn hq hmem htape hsep hlit hquery ht true,
    coeff_eq_card_matches w hm hs]
  simp only [iff_true]

open PairSweep Turing.MultiTapeTM Turing.MultiTapeTM.Universal in
/-- The coefficient of the compiler's packed processor family is the count of the joint native
program, on the endpoint words emitted by the matching sweep and the corresponding literal
processor image. -/
theorem packed_coeff_eq_completed (L : PairSweep.Layout) (m : ℕ → ℕ) (table : ConsumerTable L m)
    (desc : Desc) (n : ℕ) (hn : 24 ≤ n)
    (hhead : 2 * ((delimit (eDesc desc)).length + 1) ≤ n)
    (literal : LinkerWords.Slot ((L.wireCount + L.count) ⌈/⌉ (n / 24)) n → Bool)
    (w s : ℕ) (ν : Param (n * 2) s n →₀ ℕ) (src clock : ℕ) (mem : ℕ → ℕ)
    (hpair : ∀ (i : Fin L.count) (j : Fin 4),
      let a := matchedPackedPorts L m table desc n hn hhead (i, j)
      mem (src + 8 * i.val + 2 * j.val) = a.1.val ∧
        mem (src + 8 * i.val + 2 * j.val + 1) = a.2.val) :
    let p := (L.wireCount + L.count) ⌈/⌉ (n / 24)
    let k := 2 * n - 1
    let I := packedLayout s n k p
    let D := packedDiagram L m table desc n hn hhead literal
    n * 2 ≤ 2 ^ w → 1 < 2 ^ w → Fits w p → Fits w (space s n k p) →
    Fits w (6 * (k + 1)) → Fits w s → Fits w n → (∀ a, Fits w (ν a)) →
    (∀ j, Fits w (mem j)) → src + 8 * L.count ≤ I.wires → LiteralTape D I.wires mem →
    (∀ a, mem (I.query + (counterIndex (n * 2) s n a).val) = ν a) →
    pathTicks w s n k p (2 * L.count) ≤ clock →
    (wiringPolynomial s (word D)).coeff ν =
      (traceCount w s n k p (2 * L.count) src clock mem true : ℤ) := by
  dsimp only
  intro hm hw hp hc hstride hs hword hq hmem hsep hlit hquery ht
  have htape := packedDiagram_tape L m table desc n hn hhead literal src mem hpair
  exact coeff_eq_completed _ _ _ _ _ hm hw hp hc hstride hs hword hq hmem htape
    (by omega) hlit hquery ht

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

end
