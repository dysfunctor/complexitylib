/-
Copyright (c) 2026 Samuel Schlesinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Stack.Controller
import CslibFrontier.DataStructure.WordRAM.StateTransition
import CslibFrontier.Tactic.PolyTime

set_option linter.hashCommand false
set_option linter.privateModule false
/-! ## WordRAMDynamic -/

section WordRAMDynamicSection

/-! Nonvacuous fixed-program clients: a persistent exchange cell and a read-only array.
Both obtain arbitrary-history theorems from the same certificate interface. -/


open Cslib Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.WordRAM

namespace WordRAMDynamicTests

/-- Exchange returns the previous contents of the single maintained cell. -/
abbrev exchangeSpec (w : ℕ) : DataStructure.StateTransitionSpec :=
  DataStructure.StateTransitionSpec.ofFn (State := ℕ) (Op := ℕ) (Result := fun _ => ℕ)
    (fun s o => (o, s)) (fun _ o => Fits w o)

/-- One fixed program loads the old cell before overwriting it with the argument. -/
def exchangeProgram (w : ℕ) : DynamicProgram (exchangeSpec w) 3 where
  code := .seq (.op (.const 0 0)) (.seq (.op (.load 2 0)) (.op (.store 0 1)))
  output := 2
  input i := i == 1
  encode o _ := o
  resultBank _ := 2
  resultType _ := .nat
  resultType_eq _ := rfl

/-- The exchange cell has a genuine execution proof at every bounded word size. -/
def exchangeCertificate (w : ℕ) : DynamicCertificate (exchangeProgram w) w :=
  DynamicCertificate.ofFn (fun s x => x.Bounded w ∧ x.mem 0 = s)
    (fun h => h.1)
    (fun _ h _ _ => h)
    (fun {s x} o hr hv => by
      let x₀ := (exchangeProgram w).prepare o x
      let x₁ := x₀.set 0 0
      let x₂ := x₁.set 2 (x₁.mem (x₁.regs 0))
      let y := x₂.write (x₂.regs 0) (x₂.regs 1)
      have he : Exec w (exchangeProgram w).code x₀ y 3 :=
        (Exec.const (fits_zero w)).seq (Exec.load.seq Exec.store)
      have hy : y.mem 0 = o := by simp [y, x₂, x₁, x₀, DynamicProgram.prepare, exchangeProgram,
        Data.set, Data.write]
      have hout : y.regs 2 = s := by
        simp [y, x₂, x₁, x₀, Data.set, Data.write, DynamicProgram.prepare, hr.2]
      refine ⟨y, 3, he, ?_, ⟨?_, hy⟩⟩
      · exact congrArg some hout
      · exact he.bounded ((exchangeProgram w).prepare_bounded hr.1 (fun _ _ => hv)))

/-- A concrete initial representation exists even at word size zero. -/
theorem exchange_initial (w : ℕ) :
    (exchangeCertificate w).rep 0 (⟨fun _ => 0, fun _ => 0⟩ : Data 3) :=
  ⟨⟨fun _ => fits_zero w, fun _ => fits_zero w⟩, rfl⟩

/-- The exchange cell supports arbitrary admissible adaptive clients. -/
example (w : ℕ) {α : Type} (p : (exchangeSpec w).Client α)
    (hv : (exchangeSpec w).ValidHistory 0 ((exchangeSpec w).runClient 0 p).2.2) :
    ∃ y ts, DataStructure.Executes ((exchangeProgram w).ExecOp w) p
        ⟨fun _ => 0, fun _ => 0⟩ ((exchangeSpec w).runClient 0 p).1 y ts ∧
      (exchangeCertificate w).rep ((exchangeSpec w).runClient 0 p).2.1 y :=
  (exchangeCertificate w).impl.exists_executes p (exchange_initial w) hv

/-- Read-only array queries preserve the abstract array and return the selected entry. -/
abbrev lookupSpec (n : ℕ) : DataStructure.StateTransitionSpec :=
  DataStructure.StateTransitionSpec.ofFn (State := Fin n → ℕ) (Op := Fin n) (Result := fun _ => ℕ)
    fun s i => (s, s i)

/-- Array lookup uses one load and the final halt. -/
def lookupProgram (n : ℕ) : DynamicProgram (lookupSpec n) 2 where
  code := .op (.load 1 0)
  output := 1
  input i := i == 0
  encode i _ := i
  resultBank _ := 1
  resultType _ := .nat
  resultType_eq _ := rfl

/-- Every represented bounded array has a uniform two-instruction query implementation. -/
def lookupCertificate (w n : ℕ) (hn : Fits w n) :
    DynamicCertificate (lookupProgram n) w :=
  DynamicCertificate.ofFn (fun s x => x.Bounded w ∧ ∀ i : Fin n, x.mem i = s i)
    (fun h => h.1)
    (fun i _ _ _ => lt_trans i.isLt hn)
    (fun {_ x} i hr _ => by
      let x₀ := (lookupProgram n).prepare i x
      let y := x₀.set 1 (x₀.mem (x₀.regs 0))
      have he : Exec w (lookupProgram n).code x₀ y 1 := Exec.load
      refine ⟨y, 1, he, ?_, ⟨?_, ?_⟩⟩
      · rw [(lookupProgram n).decode_nat i y.regs rfl]
        simp [lookupProgram, y, x₀, Data.set, DynamicProgram.prepare, hr.2]
      · exact he.bounded ((lookupProgram n).prepare_bounded hr.1
          (fun _ _ => lt_trans i.isLt hn))
      · exact hr.2)

/-- A represented read-only array exists for every width and admissible array size. -/
example (w n : ℕ) (hn : Fits w n) :
    (lookupCertificate w n hn).rep (fun _ => 0) ⟨fun _ => 0, fun _ => 0⟩ :=
  ⟨⟨fun _ => fits_zero w, fun _ => fits_zero w⟩, fun _ => rfl⟩

/-- Framing protects a second cell during a concrete store to the first. -/
example (w : ℕ) (x : Data 2) (h0 : x.regs 0 = 0) (h1 : x.mem 1 = 7) :
    (HeapAssertion.pointsto 1 7).holds (x.write 0 (x.regs 1)).mem := by
  have he : TraceExec (B := .standard) w (.op (.store 0 1)) x (x.write 0 (x.regs 1)) 1
      [.write 0 (x.regs 1)] := by
    simpa [Op.probes, h0] using
      (TraceExec.op (o := .store 0 1) (w := w) (x := x) rfl)
  exact he.frame h1 (by simp [HeapAssertion.pointsto, Probe.writes])

/-- A typed exchange that writes and returns the old cell, plus overflow rejection and loop-fuel
exhaustion on `exchangeProgram 4`. -/
example :
    ((exchangeProgram 4).eval 4 0 7 ⟨fun _ => 0, fun _ => 5⟩).map
      (fun (y, answer, cost) => (y.mem 0, answer, cost)) = some (7, 5, 4) ∧
    ({ exchangeProgram 4 with code := .op (.const 2 16) } :
      DynamicProgram (exchangeSpec 4) 3 .standard).eval 4 0 7
      ⟨fun _ => 0, fun _ => 0⟩ = none ∧
    ({ exchangeProgram 4 with code := .loop (.eq 0 0) (.op (.copy 0 0)) } :
      DynamicProgram (exchangeSpec 4) 3 .standard).eval 4 2 7
      ⟨fun _ => 0, fun _ => 0⟩ = none := by
  decide

/-- Successful evaluation of a represented, admissible call supplies native execution evidence. -/
example {y : Data 3} {cost : ℕ}
    (he : (exchangeProgram 4).eval 4 0 7 ⟨fun _ => 0, fun _ => 0⟩ = some (y, 0, cost)) :
    ∃ probes, (exchangeProgram 4).ExecOp 4 ⟨fun _ => 0, fun _ => 0⟩ 7 0 y ⟨cost, probes⟩ :=
  (exchangeCertificate 4).execOp_of_eval (exchange_initial 4) (by decide) he

/--
info: 'Cslib.WordRAM.DynamicCertificate.impl' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms DynamicCertificate.impl
/--
info: 'Cslib.WordRAM.TraceExec.exec' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TraceExec.exec

/-! ## Nondeterministic two-slot allocator `StateTransitionImpl` tests -/

/-- Relational specification of a two-slot allocator: from state `(b₀, b₁) : Bool × Bool`, an
allocation operation `()` nondeterministically returns any free slot `i : Fin 2` and marks slot
`i` occupied. When both slots are free (`(false, false)`), both `0` and `1` are permitted. -/
abbrev TwoSlotAlloc : DataStructure.StateTransitionSpec where
  State := Bool × Bool
  Op := Unit
  Result _ := Fin 2
  valid s _ := s.1 = false ∨ s.2 = false
  step s _ s' i :=
    (i = 0 ∧ s.1 = false ∧ s' = (true, s.2)) ∨
    (i = 1 ∧ s.2 = false ∧ s' = (s.1, true))

instance : TwoSlotAlloc.Total where
  step_total s _ hv := by
    rcases hv with h0 | h1
    · exact ⟨(true, s.2), 0, Or.inl ⟨rfl, h0, rfl⟩⟩
    · exact ⟨(s.1, true), 1, Or.inr ⟨rfl, h1, rfl⟩⟩

/-- Six-register `.exact` Word-RAM subroutine implementing `TwoSlotAlloc` by sequential
allocation of slot `0` followed by slot `1`. -/
abbrev twoSlotCode : SubroutineCode .exact 6 0 where
  allocSpan := .op (.copy 0 1)
  initSetup := .op (.const 5 0)
  code := .seq (.op (.copy 4 5)) (.seq (.op (.const 3 1)) (.op (.exactBin .add 5 5 3)))
  frontierReg := 1
  baseReg := 0
  initParams := Fin.elim0
  curReg := 2
  zeroReg := 3
  oneReg := 4
  incCur := .exactBin .add 2 2 4
  input i := i == 2 || i == 3 || i == 4
  output := 4

/-- Representation invariant for `twoSlotCode` at word width `w` and base address `base`. -/
abbrev twoSlotRep (w base : ℕ) (s : Bool × Bool) (x : Data 6) : Prop :=
  x.Bounded w ∧ x.regs 0 = base ∧
    ((s = (false, false) ∧ x.regs 5 = 0) ∨
     (s = (true, false) ∧ x.regs 5 = 1) ∨
     (s = (true, true) ∧ x.regs 5 = 2))

/-- `StateTransitionImpl` certificate showing that `twoSlotCode` realizes the nondeterministic
`TwoSlotAlloc` specification whenever `Fits w 2`. -/
abbrev twoSlotSubroutine (w base : ℕ) (h2 : Fits w 2) :
    StateTransitionImpl twoSlotCode TwoSlotAlloc w base Fin.elim0 (false, false) where
  space := 0
  spanTime := 1
  setupTime := 1
  initPotential := 0
  charge _ _ := 3
  rep := twoSlotRep w base
  potential _ := 0
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some ⟨regs 4 % 2, Nat.mod_lt _ (by decide)⟩
  bounded hr := hr.1
  arguments_fit _ _ _ _ := fits_zero w
  encode_matches _ _ := trivial
  rep_supported {s x x'} hregs _ hx' hr := by
    refine ⟨hx', ?_, ?_⟩
    · rw [hregs 0 rfl]; exact hr.2.1
    · rw [hregs 5 rfl]; exact hr.2.2
  potential_supported _ _ _ := rfl
  clear_nodup := by decide
  params_not_clear j := j.elim0
  incCur_eval {x} hone hfit := by
    simp only [Op.eval_exactBin, BinOp.evalExact, hone, Option.bind_some, Data.put_of_fits hfit]
  span_exec {x} _ hfr _ := by
    refine ⟨x.set 0 (x.regs 1), ⟨1, Nat.le_refl 1, Exec.copy⟩, rfl, ?_, ?_, fun j => j.elim0⟩
    · simp [Data.set, hfr]
    · simp [Data.set, hfr]
  setup_exec {x₁} hx₁ hb₁ hfr₁ _ _ := by
    refine ⟨x₁.set 5 0, ⟨1, Nat.le_refl 1, Exec.const (fits_zero w)⟩, ?_, ?_, Nat.le_refl 0,
      fun _ _ => rfl⟩
    · simp [Data.set, hfr₁]
    · refine ⟨hx₁.set (fits_zero w), ?_, Or.inl ⟨rfl, by simp [Data.set]⟩⟩
      simp [Data.set, hb₁]
  step_exec {s x} _ hr hv _ := by
    have h1 : Fits w 1 := h2.of_le (by decide)
    rcases hr with ⟨hx, hb, ⟨rfl, h5⟩ | ⟨rfl, h5⟩ | ⟨rfl, _⟩⟩
    · let x₁ := x.set 4 (x.regs 5)
      let x₂ := x₁.set 3 1
      let y := x₂.set 5 (x₂.regs 5 + x₂.regs 3)
      have hfit : Fits w (x₂.regs 5 + x₂.regs 3) := by
        simpa [x₂, x₁, Data.set, h5] using h1
      have heval : (Op.exactBin .add (5 : Fin 6) 5 3).eval w x₂ = some y := by
        simp only [Op.eval_exactBin, BinOp.evalExact, Option.bind_some, Data.put_of_fits hfit, y]
      have hex : Exec w twoSlotCode.code x y 3 :=
        Exec.copy.seq ((Exec.const h1).seq (Exec.op heval))
      have hy_b : y.Bounded w := hex.bounded hx
      refine ⟨y, (true, false), 0, 3, hex, Or.inl ⟨rfl, rfl, rfl⟩, ?_, ?_,
        fun _ _ => rfl, Nat.le_refl 3⟩
      · simp [y, x₂, x₁, Data.set, h5]
      · refine ⟨hy_b, ?_, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
        · simp [y, x₂, x₁, Data.set, hb]
        · simp [y, x₂, x₁, Data.set, h5]
    · let x₁ := x.set 4 (x.regs 5)
      let x₂ := x₁.set 3 1
      let y := x₂.set 5 (x₂.regs 5 + x₂.regs 3)
      have hfit : Fits w (x₂.regs 5 + x₂.regs 3) := by
        simpa [x₂, x₁, Data.set, h5] using h2
      have heval : (Op.exactBin .add (5 : Fin 6) 5 3).eval w x₂ = some y := by
        simp only [Op.eval_exactBin, BinOp.evalExact, Option.bind_some, Data.put_of_fits hfit, y]
      have hex : Exec w twoSlotCode.code x y 3 :=
        Exec.copy.seq ((Exec.const h1).seq (Exec.op heval))
      have hy_b : y.Bounded w := hex.bounded hx
      refine ⟨y, (true, true), 1, 3, hex, Or.inr ⟨rfl, rfl, rfl⟩, ?_, ?_,
        fun _ _ => rfl, Nat.le_refl 3⟩
      · simp [y, x₂, x₁, Data.set, h5]
      · refine ⟨hy_b, ?_, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        · simp [y, x₂, x₁, Data.set, hb]
        · simp [y, x₂, x₁, Data.set, h5]
    · cases hv with
      | inl h => cases h
      | inr h => cases h

/-- Conversion of the generic modulo-two observation actually executes the remainder
instruction. The two conversion instructions preserve both persistent registers and all memory. -/
def twoSlotRecoding (w base : ℕ) (h2 : Fits w 2) :
    NativeResultRecoding TwoSlotAlloc.Result .exact 6 w
      (twoSlotSubroutine w base h2).decode (twoSlotSubroutine w base h2).rep
      (twoSlotSubroutine w base h2).potential where
  code := .seq (.op (.const 3 2)) (.op (.exactBin .mod 4 4 3))
  resultBank _ := 4
  resultType _ := .fin 2
  resultType_eq _ := rfl
  ready _ _ := True
  time := 2
  execute {s x} _ a hr hx _ hd := by
    let x₁ := x.set 3 2
    let y := x₁.set 4 (x.regs 4 % 2)
    have hmod : x.regs 4 % 2 < 2 := Nat.mod_lt _ (by decide)
    have hfit : Fits w (x.regs 4 % 2) := h2.of_le (Nat.le_of_lt hmod)
    have heval : (Op.exactBin .mod (4 : Fin 6) 4 3).eval w x₁ = some y := by
      simpa [Op.eval_exactBin, BinOp.evalExact, x₁, Data.set, y] using
        (Data.put_of_fits (x := x₁) (i := (4 : Fin 6)) hfit)
    have he : Exec (B := .exact) w
        (.seq (.op (.const 3 2)) (.op (.exactBin .mod 4 4 3))) x y 2 :=
      (Exec.const h2).seq (Exec.op heval)
    have hy : y.regs 4 = x.regs 4 % 2 := by simp [y, Data.set]
    have ha : (⟨x.regs 4 % 2, hmod⟩ : Fin 2) = a := Option.some.inj hd
    refine ⟨y, he.within, ?_, ?_, rfl, rfl⟩
    · change (if h : y.regs 4 < 2 then some (⟨y.regs 4, h⟩ : Fin 2) else none) = some a
      simp only [hy, hmod, ↓reduceDIte]
      exact congrArg some ha
    · refine ⟨he.bounded hx, ?_, ?_⟩
      · simpa [y, x₁, Data.set] using hr.2.1
      · simpa [y, x₁, Data.set] using hr.2.2

/-- The generic modulo observation is converted by two real instructions: raw `5` becomes
canonical `1`, while the persistent counter and memory retain their old contents. -/
example :
    ((twoSlotRecoding 3 0 (by decide)).code.eval 3 0
      ⟨fun i => if i = 4 then 5 else 0, fun _ => 6⟩).map
        (fun (y, n) => (y.regs 4, y.regs 5, y.mem 0, n)) = some (1, 0, 6, 2) := by
  decide

/-- Adaptive client allocating two slots sequentially and returning both indices. -/
abbrev allocPair : TwoSlotAlloc.Client (Fin 2 × Fin 2) :=
  .liftBind () fun i =>
    .liftBind () fun j =>
      .pure (i, j)

/-- `allocPair` is demonically admissible from `(false, false)` across all permitted outcomes. -/
theorem allocPair_demonicValid :
    TwoSlotAlloc.DemonicValid (false, false) allocPair := by
  refine DataStructure.StateTransitionSpec.DemonicValid.liftBind (D := TwoSlotAlloc) () _
    (Or.inl rfl) fun s₁ i h₁ => ?_
  have hv₂ : TwoSlotAlloc.valid s₁ () := by
    rcases h₁ with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact DataStructure.StateTransitionSpec.DemonicValid.liftBind (D := TwoSlotAlloc) () _ hv₂
    fun s₂ j _ => .pure s₂ (i, j)

/-- Standalone adaptive-client bound theorem via `StateTransitionImpl.toStandard` and
`StateTransitionImpl.run_client_demonic_bound`. -/
theorem twoSlot_run_client_amortized (w base : ℕ) (h2 : Fits w 2)
    {x : Data 6} (hr : (twoSlotSubroutine w base h2).rep (false, false) x) :
    ∃ a y traces s' tr,
      DataStructure.Executes
        (((twoSlotSubroutine w base h2).toStandard.toDynamicProgram
          ((twoSlotRecoding w base h2).mapSimulates .exactStandard)).ExecOp w)
        allocPair x a y traces ∧
      TwoSlotAlloc.ClientRun (false, false) allocPair a s' tr ∧
      (twoSlotSubroutine w base h2).rep s' y ∧
      traces.length = tr.length ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        TwoSlotAlloc.totalCostTranscript (fun _ _ => 6) (false, false) tr :=
  (twoSlotSubroutine w base h2).toStandard.run_client_demonic_bound
    ((twoSlotRecoding w base h2).mapSimulates .exactStandard)
    (fun _ _ _ _ => trivial) (fun _ => rfl) allocPair hr allocPair_demonicValid

/-- Canonical injective register embedding `Fin 6 → Fin 8`. -/
def embed6to8 : Fin 6 → Fin 8 := Fin.castLE (by decide)

theorem embed6to8_injective : Function.Injective embed6to8 :=
  (Fin.castLEOrderEmb (by decide : 6 ≤ 8)).injective

/-- Relocated inline call via `StateTransitionImpl.call_rename` inside an 8-register caller. -/
theorem twoSlot_call_rename (w base : ℕ) (h2 : Fits w 2)
    {x : Data 8} (hx : (x.comap embed6to8).Bounded w)
    (hr : (twoSlotSubroutine w base h2).rep (false, false) (x.comap embed6to8)) :
    ∃ z s' a t,
      ExecWithin w (.seq (.op (.const 2 0)) (twoSlotCode.code.rename embed6to8)) x z t ∧
      TwoSlotAlloc.step (false, false) () s' a ∧
      (twoSlotSubroutine w base h2).decode ()
        (z.comap embed6to8).regs = some a ∧
      (twoSlotSubroutine w base h2).rep s' (z.comap embed6to8) ∧
      Modifies (Block.mk base 0).footprint (x.set 2 0).mem z.mem ∧
      (∀ j ∉ Set.range embed6to8, z.regs j = (x.set 2 0).regs j) ∧
      t ≤ 4 := by
  have hprep : ExecWithin (B := .exact) w (.op (.const (2 : Fin 8) 0)) x (x.set 2 0) 1 :=
    ⟨1, Nat.le_refl 1, Exec.const (fits_zero w)⟩
  have hb' : ((x.set 2 0).comap embed6to8).Bounded w := by
    refine ⟨fun i => ?_, hx.2⟩
    by_cases hi : embed6to8 i = 2
    · simp [Data.comap, Data.set, hi, fits_zero w]
    · simp only [Fin.isValue, Data.comap_regs, Data.set_regs, Function.update_of_ne hi]
      exact hx.1 i
  have hreg : ∀ i : Fin 6, twoSlotCode.input i = false →
      (x.set 2 0).regs (embed6to8 i) = x.regs (embed6to8 i) := by
    intro i hi
    have hne : embed6to8 i ≠ 2 := by
      fin_cases i <;> revert hi <;> decide
    simp [Data.set, Function.update_of_ne hne]
  obtain ⟨z, s', a, t, he, hstep, hdec, hrep, hmod, hframe, ht⟩ :=
    (twoSlotSubroutine w base h2).call_rename
      embed6to8_injective () hr (Or.inl rfl) hprep hb' hreg (fun _ _ => rfl) trivial
  exact ⟨z, s', a, t, he, hstep, hdec, hrep, hmod, hframe, by omega⟩

/-- Two-operation sequence `[(), ()]` is demonically valid from `(false, false)`. -/
theorem twoSlot_validOpSeq :
    TwoSlotAlloc.ValidOpSeq (false, false) [(), ()] := by
  refine ⟨Or.inl rfl, fun s₁ a₁ h₁ => ?_⟩
  rcases h₁ with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
  · exact ⟨Or.inr rfl, fun _ _ _ => trivial⟩
  · exact ⟨Or.inl rfl, fun _ _ _ => trivial⟩

/-- Flat-program execution on fresh zeroed memory via `StateTransitionImpl.run_ops_exact_fresh`. -/
theorem twoSlot_run_ops_fresh (w base : ℕ) (h2 : Fits w 2)
    {d₀ : Data 6} (hd₀ : d₀.Bounded w) (hfr : d₀.regs 1 = base)
    (hz : ∀ a ∈ (Block.mk base 0).footprint, d₀.mem a = 0) :
    ∃ pc₀ x₀ t_init tr s_fin z t_ops,
      Runs w twoSlotCode.initFreshProg ⟨0, d₀⟩ ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step w twoSlotCode.initFreshProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Modifies (Block.mk base 0).footprint d₀.mem x₀.mem ∧
      (twoSlotSubroutine w base h2).RunsOps
        (twoSlotSubroutine w base h2).prepareRegs (false, false) x₀ [(), ()] tr s_fin z
        t_ops ∧
      tr.ops = [(), ()] ∧
      TwoSlotAlloc.ValidTranscript (false, false) tr s_fin ∧
      (twoSlotSubroutine w base h2).rep s_fin z ∧
      t_init ≤ 2 ∧
      t_ops ≤ TwoSlotAlloc.totalCostTranscript (fun _ _ => 4) (false, false) tr := by
  obtain ⟨pc₀, x₀, t_init, tr, s_fin, z, t_ops, hruns, hhalt, hmod, hops_run, hops, htr, hrep,
      ht_init, ht_ops⟩ :=
    (twoSlotSubroutine w base h2).run_ops_exact_fresh
      hd₀ hfr (fun j => j.elim0) hz [(), ()] twoSlot_validOpSeq
  exact ⟨pc₀, x₀, t_init, tr, s_fin, z, t_ops, hruns, hhalt, hmod, hops_run, hops, htr, hrep,
    ht_init, by simpa using ht_ops⟩

/-- Flat-program execution on reusable dirty memory via
`StateTransitionImpl.run_ops_exact_reusable`. -/
theorem twoSlot_run_ops_reusable (w base : ℕ) (h2 : Fits w 2)
    {d₀ : Data 6} (hd₀ : d₀.Bounded w) (hfr : d₀.regs 1 = base) :
    ∃ pc₀ x₀ t_init tr s_fin z t_ops,
      Runs w twoSlotCode.initClearProg ⟨0, d₀⟩ ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step w twoSlotCode.initClearProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Modifies (Block.mk base 0).footprint d₀.mem x₀.mem ∧
      (twoSlotSubroutine w base h2).RunsOps
        (twoSlotSubroutine w base h2).prepareRegs (false, false) x₀ [(), ()] tr s_fin z
        t_ops ∧
      tr.ops = [(), ()] ∧
      TwoSlotAlloc.ValidTranscript (false, false) tr s_fin ∧
      (twoSlotSubroutine w base h2).rep s_fin z ∧
      t_init ≤ 8 ∧
      t_ops ≤ TwoSlotAlloc.totalCostTranscript (fun _ _ => 4) (false, false) tr := by
  obtain ⟨pc₀, x₀, t_init, tr, s_fin, z, t_ops, hruns, hhalt, hmod, hops_run, hops, htr, hrep,
      ht_init, ht_ops⟩ :=
    (twoSlotSubroutine w base h2).run_ops_exact_reusable
      hd₀ hfr (fun j => j.elim0) [(), ()] twoSlot_validOpSeq
  exact ⟨pc₀, x₀, t_init, tr, s_fin, z, t_ops, hruns, hhalt, hmod, hops_run, hops, htr, hrep,
    ht_init, by simpa using ht_ops⟩

end WordRAMDynamicTests

end WordRAMDynamicSection

/-! ## WordRAMController -/

section WordRAMControllerSection

/-!
# Controller certificates on concrete code

An adaptive client of the exchange cell passes the first answer into a second exchange with one
fixed continuation fragment. Additional tests exercise charged branching and initialization,
both exact execution paths, the smallest admissible word width, rejection of a false budget, and
`fun_prop` reuse of the compiled stack controller's polynomial-time certificate.
-/


namespace CslibFrontierTests.WordRAMController

open Cslib Cslib.WordRAM WordRAMDynamicTests

private def firstPrep (v : ℕ) : Code .standard 3 := .op (.const 1 v)
private def secondPrep : Code .standard 3 := .op (.copy 1 2)

private def entry (w : ℕ) (s : ℕ) (x : Data 3) : Prop := (exchangeCertificate w).rep s x

private def mid (w a : ℕ) (s : ℕ) (x : Data 3) : Prop := entry w s x ∧ x.regs 2 = a

private theorem exchange_exec (w : ℕ) (x : Data 3) : ∃ y, Exec w (exchangeProgram w).code x y 3 :=
  ⟨_, (Exec.const (fits_zero w)).seq (Exec.load.seq Exec.store)⟩

private theorem first_refines {w v : ℕ} (hv : Fits w v) :
    Refines w (entry w) (D := exchangeSpec w) (.liftBind v fun a => .pure a)
      (mid w) (fun _ _ => 4) (.seq (firstPrep v) (exchangeProgram w).code) := by
  have hcall := Refines.call (exchangeCertificate w) v
    (pre := entry w) (prep := firstPrep v) (setup := fun _ _ => 1) (body := fun _ _ => 3)
    (fun _ _ h => ⟨h, hv⟩)
    (by
      intro s x _
      have he : (exchangeProgram w).prepare v x = x.set 1 v := by
        ext i
        · fin_cases i <;> simp [exchangeProgram, DynamicProgram.prepare, Data.set]
        · rfl
      rw [he]
      exact (Exec.const hv).within)
    (by
      intro s x _ y n he
      obtain ⟨z, hz⟩ := exchange_exec w ((exchangeProgram w).prepare v x)
      obtain ⟨_, rfl⟩ := he.unique hz
      exact le_rfl)
  exact hcall.consequence (fun _ _ h => h)
    (fun a s x h => ⟨h.1, Option.some.inj (h.2 : some (x.regs 2) = some a)⟩)
    (fun _ _ _ => le_rfl)

private theorem second_refines {w a : ℕ} :
    Refines w (mid w a) (D := exchangeSpec w) (.liftBind a fun b => .pure b)
      (mid w) (fun _ _ => 4) (.seq secondPrep (exchangeProgram w).code) := by
  have hv : ∀ s x, mid w a s x → (exchangeSpec w).valid s a := fun s x hx =>
    hx.2 ▸ hx.1.1.1 2
  have hcall := Refines.call (exchangeCertificate w) a
    (pre := mid w a) (prep := secondPrep) (setup := fun _ _ => 1) (body := fun _ _ => 3)
    (fun s x h => ⟨h.1, hv s x h⟩)
    (by
      intro s x hx
      have he : (exchangeProgram w).prepare a x = x.set 1 (x.regs 2) := by
        ext i
        · fin_cases i <;> simp_all [exchangeProgram, DynamicProgram.prepare, Data.set, mid]
        · rfl
      rw [he]
      exact Exec.copy.within)
    (by
      intro s x _ y n he
      obtain ⟨z, hz⟩ := exchange_exec w ((exchangeProgram w).prepare a x)
      obtain ⟨_, rfl⟩ := he.unique hz
      exact le_rfl)
  exact hcall.consequence (fun _ _ h => h)
    (fun b s x h => ⟨h.1, Option.some.inj (h.2 : some (x.regs 2) = some b)⟩)
    (fun _ _ _ => le_rfl)

/-- Exchange `v` in, then put the old contents back: the second argument is the first answer, with
fixed code for every answer. -/
private def swapBack (w v : ℕ) : (exchangeSpec w).Client ℕ := do
  let a ← (exchangeSpec w).call v
  (exchangeSpec w).call a

private def swapCode (v : ℕ) : Code .standard 3 :=
  .seq (.seq (firstPrep v) (exchangeProgram 0).code) (.seq secondPrep (exchangeProgram 0).code)

/-- The second operation's argument is the first observation. -/
private theorem adaptive_refines {w v : ℕ} (hv : Fits w v) :
    Refines w (entry w) (swapBack w v) (mid w) (fun _ _ => 8) (swapCode v) :=
  Refines.bind_ofFn (first_refines hv) (fun _ => second_refines) (fun _ _ _ _ _ _ _ => le_rfl)

/-- Initialization is an actual register write, followed by the composed adaptive certificate. -/
private theorem initialized_refines {w v : ℕ} (hv : Fits w v) :
    Refines w (D := exchangeSpec w) (fun s x => s = 0 ∧ x = Data.init []) (swapBack w v) (mid w)
      (fun _ _ => 9)
      (.seq (.op (.const 2 0)) (swapCode v)) := by
  refine Refines.prepend (setup := fun _ _ => 1) ?_ (adaptive_refines hv)
    (fun _ _ _ _ _ => le_rfl)
  rintro s x ⟨rfl, rfl⟩
  refine ⟨(Data.init [] : Data 3).set 2 0, (Exec.const (fits_zero w)).within, ?_⟩
  exact ⟨((Data.Bounded.init (by simp [InputFits, fits_zero])).set (fits_zero w)), rfl⟩

/-- The same continuation code restores a different observed cell. -/
example : ∃ y, ExecWithin 3 (swapCode 6) ⟨fun _ => 0, fun _ => 5⟩ y 8 ∧
    y.mem 0 = 5 ∧ y.regs 2 = 6 := by
  have hr : entry 3 5 ⟨fun _ => 0, fun _ => 5⟩ :=
    ⟨⟨fun _ => fits_zero 3, fun _ => show Fits 3 5 by decide⟩, rfl⟩
  obtain ⟨_, y, he, ⟨hent, hy⟩⟩ :=
    (adaptive_refines (w := 3) (show Fits 3 6 by decide)).toOfFn hr
  exact ⟨y, he, hent.2, hy⟩

private theorem branch_refines {w n : ℕ} (h2 : Fits w 2) :
    Refines (D := exchangeSpec w) (B := .standard) w
      (fun s (x : Data 3) => s = 0 ∧ x.regs 2 = n ∧ x.regs 0 = 0)
      (if n = 0 then .pure 1 else .pure 2)
      (fun (a : ℕ) _ y => y.regs 2 = a) (fun _ _ => 3)
      (.branch (.eq 2 0) (.op (.const 2 1)) (.op (.const 2 2))) := by
  apply Refines.branch (n = 0)
  · intro s x hx
    change x.regs 2 = x.regs 0 ↔ n = 0
    rw [hx.2.1, hx.2.2]
  · apply Refines.pure
    intro s x _
    exact ⟨x.set 2 1, (Exec.const (h2.of_le (by decide))).within, by simp [Data.set]⟩
  · apply Refines.pure
    intro s x _
    exact ⟨x.set 2 2, (Exec.const h2).within, by simp [Data.set]⟩

private theorem swap_executes :
    Executes 2 ((exchangeProgram 2).code.program (2 : Fin 3)) (State.init [0]) 1 4 := by
  obtain ⟨y, he⟩ := exchange_exec 2 (Data.init [0])
  have hy : y.regs 2 = 1 := by
    obtain ⟨rfl, -⟩ := he.unique ((Exec.const (fits_zero 2)).seq (Exec.load.seq Exec.store))
    simp [Data.set, Data.write, Data.init]
  simpa only [hy, State.init] using he.executes 2

example :
    (∃ y, ExecWithin (B := .standard) 2
      (.branch (.eq 2 0) (.op (.const 2 1)) (.op (.const 2 2)))
      (Data.init [] : Data 3) y 3 ∧ y.regs 2 = 1) ∧
    (∃ y, ExecWithin (B := .standard) 2
      (.branch (.eq 2 0) (.op (.const 2 1)) (.op (.const 2 2)))
      ((Data.init [] : Data 3).set 2 1) y 3 ∧ y.regs 2 = 2) ∧
    Executes 2 ((exchangeProgram 2).code.program (2 : Fin 3)) (State.init [0]) 1 4 := by
  obtain ⟨_, y₀, he₀, hr₀⟩ := (branch_refines (n := 0) (show Fits 2 2 by decide)).toOfFn
    (x := Data.init []) ⟨rfl, rfl, rfl⟩
  obtain ⟨_, y₁, he₁, hr₁⟩ := (branch_refines (n := 1) (show Fits 2 2 by decide)).toOfFn
    (x := (Data.init []).set 2 1) ⟨rfl, by simp [Data.set], by decide⟩
  exact ⟨⟨y₀, he₀, hr₀⟩, ⟨y₁, he₁, hr₁⟩, swap_executes⟩

/-- The actual execution refutes a three-step whole-program budget. -/
theorem rejects_short_budget :
    ¬∃ t ≤ 3, Executes 2 ((exchangeProgram 2).code.program (2 : Fin 3)) (State.init [0]) 1 t := by
  rintro ⟨t, ht, he⟩
  have hn : t = 4 := (he.unique swap_executes).2
  omega

private theorem nonuniform_positive_polytime :
    ComputableInPolyTime .standard DataStructure.Stack.Controller.positive
      (fun _ n => [n]) (fun _ => 1) :=
  DataStructure.Stack.Controller.positive_polytime.computableInPolyTime

attribute [local fun_prop] nonuniform_positive_polytime

/-- `positive` unfolds in `module` mode without `import all`, satisfies the explicit constant-time
and `fun_prop` polynomial-time certificates at unit size, and requires word width at least three
for the `Fits w 4` frontier guard (`¬ Fits 2 4`). -/
example :
    DataStructure.Stack.Controller.positive 0 = 1 ∧
    DataStructure.Stack.Controller.positive 5 = 5 ∧
    ¬ Fits 2 4 ∧
    (∃ C, UniformComputableInTime .standard DataStructure.Stack.Controller.positive
      (fun _ n => [n]) (fun _ _ => C) (fun _ w => 3 ≤ w)) ∧
    UniformComputableInPolyTime .standard DataStructure.Stack.Controller.positive
      (fun _ n => [n]) (fun _ => 1) ∧
    ComputableInPolyTime .standard DataStructure.Stack.Controller.positive
      (fun _ n => [n]) (fun _ => 1) :=
  ⟨rfl, rfl, by decide, ⟨_, DataStructure.Stack.Controller.positive_constTime⟩,
    by fun_prop, by fun_prop⟩

/-- The family puts its width in the instruction's literal, rather than reading it at runtime. -/
private def widthCountdown (w : ℕ) : Code .standard 3 :=
  .seq (.op (.const 0 w)) (.seq (.op (.const 1 1))
    (.seq (.loop (.lt 2 0) (.op (.bin .sub 0 0 1)))
      (.seq (.op (.load 0 1)) (.loop (.lt 2 0) (.op (.bin .sub 0 0 1))))))

/-- One subtraction per iteration, including the loop's branches and final exit. -/
private theorem countdown_exec {w : ℕ} {x : Data 3}
    (h1 : x.regs 1 = 1) (h2 : x.regs 2 = 0) (hf : Fits w (x.regs 0)) :
    ∃ y, ExecWithin (B := .standard) w (.loop (.lt 2 0) (.op (.bin .sub 0 0 1)))
      x y (x.regs 0 * 3 + 2) ∧
      y.regs 0 = 0 ∧ y.regs 1 = 1 ∧ y.regs 2 = 0 ∧ y.mem = x.mem := by
  let I : Data 3 → Prop := fun y =>
    y.regs 1 = 1 ∧ y.regs 2 = 0 ∧ Fits w (y.regs 0) ∧ y.mem = x.mem
  obtain ⟨y, he, hI, hc⟩ := ExecWithin.loop_invariant (B := Basis.standard)
    (cond := .lt 2 0) (body := .op (.bin .sub 0 0 1)) I (fun y => y.regs 0)
    (T := 1) (by
      intro y hy hc
      have hb : Fits w (BinOp.sub.eval (y.regs 0) (y.regs 1)) := by
        exact hy.2.2.1.of_le (Nat.sub_le _ _)
      refine ⟨y.set 0 (BinOp.sub.eval (y.regs 0) (y.regs 1)),
        ExecWithin.bin hb, ?_, ?_⟩
      · simpa +decide [I, Data.set] using And.intro hy.1
          (And.intro hy.2.1 (And.intro hb hy.2.2.2))
      · change y.regs 2 < y.regs 0 at hc
        simp only [Data.set, Function.update_self, BinOp.eval, hy.1]
        have := hy.2.1
        omega)
    (show I x from ⟨h1, h2, hf, rfl⟩)
  refine ⟨y, he, ?_, hI.1, hI.2.1, hI.2.2.2⟩
  change ¬y.regs 2 < y.regs 0 at hc
  have := hI.2.1
  omega

/-- The encoded second word varies with width; both countdowns are charged in the budget. -/
private theorem widthCountdown_computes :
    ComputableInTime .standard (fun _ => 0) (fun w n => [n, w])
      (fun n w => 3 * w + 3 * n + 8) (fun _ w => 1 ≤ w) := by
  apply ComputableInTime.of_code widthCountdown 0
      (time := fun n w => 3 * w + 3 * n + 7)
  · exact ⟨12, fun _ => by simp [widthCountdown]⟩
  · intro n
    let w := max 2 n
    have hw : 2 ≤ w := le_max_left _ _
    refine ⟨w, by lia, ?_, ?_⟩
    · exact (show Fits 2 2 by decide).mono hw
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact (fits_self v).mono (le_max_right _ _)
      · exact fits_self w
  · intro n w hw hi
    have h1 : Fits w 1 := fits_one (by omega)
    let x : Data 3 := ((Data.init [n, w]).set 0 w).set 1 1
    have hx0 : x.regs 0 = w := by simp +decide [x, Data.set]
    obtain ⟨y, hy, hy0, hy1, hy2, hym⟩ := countdown_exec (x := x)
      (by simp [x, Data.set]) (by simp +decide [x, Data.set, Data.init])
      (by simpa +decide [x, Data.set] using fits_self w)
    have hn : Fits w n := hi.2 n (by simp)
    let z := y.set 0 (y.mem (y.regs 1))
    have hz0 : z.regs 0 = n := by simp [z, Data.set, hy1, hym, x, Data.init]
    obtain ⟨v, hv, hv0, _, _, _⟩ := countdown_exec (x := z)
      (by simpa +decide [z, Data.set] using hy1)
      (by simpa +decide [z, Data.set] using hy2) (hz0 ▸ hn)
    refine ⟨v, ?_, hv0⟩
    have he := ExecWithin.seq
      (ExecWithin.const (x := Data.init [n, w]) (d := 0) (fits_self w))
      (ExecWithin.seq (ExecWithin.const h1)
        (ExecWithin.seq hy (ExecWithin.seq (ExecWithin.load (d := 0) (a := 1)) hv)))
    exact he.mono (by rw [hx0, hz0]; omega)

-- A concrete fitting instance demonstrates that the family contract is not vacuous.
example : InputFits 3 [5, 3] ∧
    (∃ r, ∃ P : WordSizeDependentProgram .standard r, P.BoundedCode ∧
      ∃ t, Executes 3 (P 3) (State.init [5, 3]) 0 t ∧ t ≤ 32) := by
  obtain ⟨r, P, hP, hp, _⟩ := widthCountdown_computes
  exact ⟨by decide, r, P, hP, hp 5 3 (show 1 ≤ 3 by decide) (by decide)⟩

example (_f : ℕ → ℕ) : True := by
  fail_if_success
    have : UniformComputableInPolyTime .standard _f (fun _ n => [n]) id := by polytime
  trivial

-- A RAM hypothesis is not a Turing-machine certificate.
example (_f : ℕ → ℕ)
    (_h : UniformComputableInPolyTime .standard _f (fun _ n => [n]) id) : True := by
  fail_if_success
    have : Turing.MultiTapeTM.ComputableInPolyTime _f
        Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat := by polytime
  trivial

/-! ## Relational demonic caller admissibility regression -/

/-- Operations for the relational controller regression test. -/
inductive ChoiceOp : Type
  | choose
  | bad

/-- Return types for `ChoiceOp`. -/
abbrev ChoiceResult : ChoiceOp → Type
  | .choose => Bool
  | .bad => Unit

/-- Relational specification where `choose` may return either Boolean, while `bad` is never
admissible (`valid := False`). -/
abbrev choiceSpec : DataStructure.StateTransitionSpec where
  State := Unit
  Op := ChoiceOp
  Result := ChoiceResult
  step _ o _ a :=
    match o, a with
    | .choose, _ => True
    | .bad, () => True
  valid _ o :=
    match o with
    | .choose => True
    | .bad => False

/-- Concrete implementation that angelically realizes `choose` by writing `1` (`true`) to register
`0`. -/
def choiceProg : DynamicProgram choiceSpec 1 where
  code := .op (.const 0 1)
  output := 0
  input _ := true
  encode _ _ := 0
  resultBank _ := 0
  resultType
    | .choose => .bool
    | .bad => .unit
  resultType_eq o := by cases o <;> rfl

/-- Dynamic certificate for `choiceProg`. -/
def choiceCert : DynamicCertificate choiceProg 3 where
  rep _ x := x.Bounded 3
  bounded hr := hr
  arguments_fit _ _ _ _ := fits_zero 3
  execute {_ x} o hr hv := by
    cases o with
    | choose =>
      have hex : Exec 3 choiceProg.code (choiceProg.prepare .choose x)
          ((choiceProg.prepare .choose x).set 0 1) 1 :=
        Exec.const (B := Basis.standard) (x := choiceProg.prepare .choose x) (d := 0)
          (show Fits 3 1 by decide)
      refine ⟨(choiceProg.prepare .choose x).set 0 1, (), true, 1, hex, trivial,
        by
          change some (cast _ true) = some true
          exact congrArg some (cast_eq _ true), ?_⟩
      exact (choiceProg.prepare_bounded hr (fun _ _ => fits_zero 3)).set (show Fits 3 1 by decide)
    | bad => exact False.elim hv

private theorem choose_refines :
    Refines 3 (D := choiceSpec) (fun _ (x : Data 1) => x.Bounded 3)
      (.liftBind .choose fun b => .pure b)
      (fun _ _ y => y.Bounded 3)
      (fun _ _ => 2)
      (.seq (.op (.const 0 0)) choiceProg.code) := by
  have hcall := Refines.call choiceCert .choose
    (pre := fun _ (x : Data 1) => x.Bounded 3)
    (prep := .op (.const 0 0)) (setup := fun _ _ => 1) (body := fun _ _ => 1)
    (fun _ _ hx => ⟨hx, trivial⟩)
    (fun _ x _ => by
      have hprep : choiceProg.prepare .choose x = x.set 0 0 := by
        ext i
        · fin_cases i; rfl
        · rfl
      rw [hprep]
      exact (Exec.const (B := Basis.standard) (x := x) (d := 0) (fits_zero 3)).within)
    (by
      intro _ x _ y n he
      have hex : Exec 3 choiceProg.code (choiceProg.prepare .choose x)
          ((choiceProg.prepare .choose x).set 0 1) 1 :=
        Exec.const (B := Basis.standard) (x := choiceProg.prepare .choose x) (d := 0)
          (show Fits 3 1 by decide)
      obtain ⟨_, rfl⟩ := he.unique hex
      exact le_rfl)
  exact hcall.consequence (fun _ _ h => h)
    (fun _ _ _ h => h.1)
    (fun _ _ _ => le_rfl)

/-- A caller whose continuation is admissible after *both* permitted answers (`true` and `false`) of
`choose`. -/
def validAfterBothClient : choiceSpec.Client Unit := do
  let b ← choiceSpec.call .choose
  if b then .pure () else .pure ()

/-- `Refines.bind` certifies `validAfterBothClient` on the relational specification `choiceSpec`. -/
example :
    Refines 3 (D := choiceSpec) (fun _ (x : Data 1) => x.Bounded 3)
      validAfterBothClient
      (fun _ _ y => y.Bounded 3)
      (fun _ _ => 3)
      (.seq (.seq (.op (.const 0 0)) choiceProg.code) (.op (.const 0 0))) := by
  refine Refines.bind (next := fun _ _ _ => 1) choose_refines
    (fun b => ?_)
    (fun _ _ _ _ _ _ _ => le_rfl)
    (fun _ _ _ b s' _ _ => by cases b <;> exact .pure s' ())
  cases b <;>
    exact Refines.pure () fun _ x hx =>
      ⟨x.set 0 0, (Exec.const (B := Basis.standard) (x := x) (d := 0) (fits_zero 3)).within,
        hx.set (fits_zero 3)⟩

/-- A caller that issues `bad` (`valid := False`) when `choose` returns `false`, while succeeding
when `choose` returns `true`. -/
def badAfterFalseClient : choiceSpec.Client Unit := do
  let b ← choiceSpec.call .choose
  if b then .pure () else choiceSpec.call .bad

/-- Choosing `true` produces a valid `ClientRun` of `badAfterFalseClient`. -/
example : choiceSpec.ClientRun () badAfterFalseClient () () [⟨ChoiceOp.choose, true, ()⟩] :=
  DataStructure.StateTransitionSpec.ClientRun.liftBind (D := choiceSpec) (s₁ := ()) ChoiceOp.choose
    (fun b => if b then .pure () else .liftBind .bad fun u => .pure u)
    true trivial trivial (DataStructure.StateTransitionSpec.ClientRun.pure (D := choiceSpec) () ())

/-- `Refines` rejects `badAfterFalseClient` for any machine program and budget, because the
permitted `false` outcome of `choose` reaches `bad` and violates demonic caller admissibility. -/
example (budget : Unit → Data 1 → ℕ) (code : Code .standard 1) :
    ¬ Refines 3 (D := choiceSpec) (fun _ x => x = Data.init [])
        badAfterFalseClient (fun _ _ _ => True) budget code := by
  intro href
  obtain ⟨hdemonic, _⟩ := href () (Data.init []) rfl
  obtain ⟨_, hk⟩ :=
    (choiceSpec.demonicValid_liftBind_iff () ChoiceOp.choose
      (fun b : Bool => if b then .pure () else .liftBind ChoiceOp.bad fun u => .pure u)).mp hdemonic
  have hfalse := hk () false trivial
  obtain ⟨hbad, _⟩ :=
    (choiceSpec.demonicValid_liftBind_iff () ChoiceOp.bad (fun u => .pure u)).mp hfalse
  exact hbad

/-- info: 'Cslib.WordRAM.Refines.bind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Refines.bind
/-- info: 'Cslib.WordRAM.Refines.bind_ofFn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Refines.bind_ofFn
/--
info: 'Cslib.WordRAM.Refines.call' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Refines.call

end CslibFrontierTests.WordRAMController

end WordRAMControllerSection
