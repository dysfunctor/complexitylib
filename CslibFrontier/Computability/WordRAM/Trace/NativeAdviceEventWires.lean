/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AdviceEventWires
public import CslibFrontier.Computability.WordRAM.RegisterCopy
public import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.WordRAM.Trace.AdviceEventWires

/-!
# Native wire query for the advice and timestamp input substitution
-/

public section

namespace Cslib.WordRAM.Probe.InitialEvents.Native

/-- Dimensions of the initial memory-event graph and the base of its interleaved advice words. -/
structure Layout where
  /-- Timestamp width. -/
  depth : ℕ
  /-- Memory address width. -/
  address : ℕ
  /-- Memory value width. -/
  value : ℕ
  /-- Count of live records. -/
  live : ℕ
  /-- Count of advice writes. -/
  count : ℕ
  /-- Count of leading blank reads. -/
  padding : ℕ
  /-- Beginning of the consecutive address/value table. -/
  adviceBase : ℕ

/-- Each advice row occupies consecutive address and value cells. -/
def AdviceTape (L : Layout) (advice : ℕ → ℕ × ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ j < L.count, mem (L.adviceBase + 2 * j) = (advice j).1 ∧
    mem (L.adviceBase + 2 * j + 1) = (advice j).2

private abbrev addrWidth : Fin 21 := 0
private abbrev stampWidth : Fin 21 := 1
private abbrev rawStride : Fin 21 := 2
private abbrev stride : Fin 21 := 3
private abbrev keyWidth : Fin 21 := 4
private abbrev wordEnd : Fin 21 := 5
private abbrev input : Fin 21 := 6
private abbrev pad : Fin 21 := 7
private abbrev liveStart : Fin 21 := 8
private abbrev pin : Fin 21 := 9
private abbrev adviceBase : Fin 21 := 10
private abbrev zero : Fin 21 := 11
private abbrev one : Fin 21 := 12
private abbrev two : Fin 21 := 13
private abbrev row : Fin 21 := 14
private abbrev column : Fin 21 := 15
/-- The queried wire is returned in this register. -/
abbrev output : Fin 21 := 16
private abbrev offset : Fin 21 := 17
private abbrev source : Fin 21 := 18
private abbrev shift : Fin 21 := 19
private abbrev value : Fin 21 := 20

private def arith (op : BinOp) (d a b : Fin 21) : Code .exact 21 :=
  .op (.exactBin op d a b)

private def emitBit : Code .exact 21 :=
  .seq (arith .shiftRight value value shift) <|
  .seq (arith .mod value value two) (arith .add output input value)

private def readAdviceBit : Code .exact 21 :=
  .seq (arith .sub offset row pad) <|
  .seq (arith .mul offset offset two) <|
  .seq (arith .add source adviceBase offset) <|
  .seq (.branch (.lt addrWidth column)
    (.seq (arith .add source source one) (arith .sub shift wordEnd column))
    (arith .sub shift addrWidth column)) <|
  .seq (.op (.load value source)) emitBit

private def raw : Code .exact 21 :=
  .branch (.lt row pad) (.op (.copy output input)) <|
    .branch (.lt row liveStart)
      (.branch (.eq column zero) (arith .add output input one) readAdviceBit) <|
      .seq (arith .sub offset row liveStart) <|
      .seq (arith .mul offset offset rawStride) (arith .add output offset column)

private def timestamp : Code .exact 21 :=
  .seq (arith .sub shift column addrWidth) <|
  .seq (arith .add shift shift one) <|
  .seq (arith .sub shift stampWidth shift) <|
  .seq (.op (.copy value row)) emitBit

/-- Fixed native query for any numbered output pin of the advice/timestamp substitution. -/
def code : Code .exact 21 :=
  .seq (arith .div row pin stride) <|
  .seq (arith .mod column pin stride) <|
  .branch (.lt column addrWidth) (.seq (arith .add column column one) raw) <|
    .branch (.lt column keyWidth) timestamp <|
      .seq (arith .sub column column keyWidth) <|
      .branch (.lt column rawStride) raw (.op (.copy output input))

/-- The public inputs to one native wire query. -/
def initial (L : Layout) (i : ℕ) (mem : ℕ → ℕ) : Data 21 :=
  ⟨![L.address, L.depth, rawBits L.address L.value, eventBits L.depth L.address L.value,
    L.address + L.depth, L.address + L.value, L.live * rawBits L.address L.value,
    L.padding, L.padding + L.count, i, L.adviceBase, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- Word-space sufficient for the operands and all physical advice-table addresses. -/
def bound (L : Layout) (i : ℕ) : ℕ :=
  let B := rawBits L.address L.value
  2 + i * B + i + eventBits L.depth L.address L.value +
    L.live * B + L.padding + L.count + L.adviceBase + 2 * L.count

private theorem bit_nat (x j : ℕ) : (x >>> j) % 2 = (x.testBit j).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h : x / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h1 : x / 2 ^ j % 2 = 1
  · simp [h1]
  · have h0 : x / 2 ^ j % 2 = 0 := by omega
    simp [h0]

/-- The fixed query takes at most 23 instructions, returning the exact wire number
without altering the advice tape or any other memory. -/
theorem code_exec (w : ℕ) (L : Layout) (advice : ℕ → ℕ × ℕ) (i : ℕ) (mem : ℕ → ℕ)
    (hAdvice : AdviceTape L advice mem)
    (hWords : ∀ j < L.count, Fits w (advice j).1 ∧ Fits w (advice j).2)
    (hf : Fits w (bound L i)) :
    ∃ y, ExecWithin w code (initial L i mem) y 23 ∧ y.mem = mem ∧
      y.regs output = wire L.depth L.address L.value L.live L.count L.padding advice i := by
  let x := initial L i mem
  let B := rawBits L.address L.value
  let Q := eventBits L.depth L.address L.value
  let r := i / Q
  let c := i % Q
  have hQ : 0 < Q := Nat.add_pos_right _ (Nat.succ_pos _)
  have hR : r ≤ i := Nat.div_le_self _ _
  have hC : c < Q := Nat.mod_lt _ hQ
  have hf' : Fits w (2 + i * B + i + Q + L.live * B
      + L.padding + L.count + L.adviceBase + 2 * L.count) := hf
  have hDimensions : L.address + L.depth ≤ Q ∧ L.address + L.value + 1 ≤ Q := by
    dsimp [Q, eventBits]
    omega
  have hMul (j : ℕ) (hj : j ≤ r) : j * B ≤ i * B :=
    Nat.mul_le_mul_right _ (hj.trans hR)
  have hLiveMul : (r - (L.padding + L.count)) * B ≤ i * B :=
    hMul _ (Nat.sub_le _ _)
  have hAddress (j : ℕ) (hj : j < L.count) :
      mem (L.adviceBase + j * 2) = (advice j).1 ∧
      mem (L.adviceBase + j * 2 + 1) = (advice j).2 := by
    simpa only [Nat.mul_comm j] using hAdvice j hj
  have hLoadAddress (j : ℕ) (hj : j < L.count) :
      mem (L.adviceBase + j * 2) = (advice j).1 := (hAddress j hj).1
  have hLoadValue (j : ℕ) (hj : j < L.count) :
      mem (L.adviceBase + j * 2 + 1) = (advice j).2 := (hAddress j hj).2
  have hFst (j shift : ℕ) (hj : j < L.count) :
      Fits w ((advice j).1 >>> shift) := (hWords j hj).1.of_le (Nat.shiftRight_le _ _)
  have hSnd (j shift : ℕ) (hj : j < L.count) :
      Fits w ((advice j).2 >>> shift) := (hWords j hj).2.of_le (Nat.shiftRight_le _ _)
  have hShift (shift : ℕ) : r >>> shift ≤ r := Nat.shiftRight_le _ _
  have hBit (v : ℕ) : v % 2 < 2 := Nat.mod_lt _ (by decide)
  have hx :
      x.regs addrWidth = L.address ∧ x.regs stampWidth = L.depth ∧ x.regs rawStride = B ∧
      x.regs stride = Q ∧ x.regs keyWidth = L.address + L.depth ∧
      x.regs wordEnd = L.address + L.value ∧ x.regs input = L.live * B ∧
      x.regs pad = L.padding ∧ x.regs liveStart = L.padding + L.count ∧
      x.regs pin = i ∧ x.regs adviceBase = L.adviceBase ∧
      x.regs zero = 0 ∧ x.regs one = 1 ∧ x.regs two = 2 ∧ x.mem = mem :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ha, hd, hB, hq, hk, haw, hi, hp, hl, hPin, hb, h0, h1, h2, hm⟩ := hx
  suffices h : WP.Exact w code x fun y t => t ≤ 23 ∧ y.mem = mem ∧
      y.regs output = wire L.depth L.address L.value L.live L.count L.padding advice i by
    obtain ⟨y, t, he, ht, hM, hOut⟩ := h
    exact ⟨y, ⟨t, ht, he⟩, hM, hOut⟩
  have hDiv : i / Q = r := rfl
  have hMod : i % Q = c := rfl
  have hCol : c + 1 ≤ L.address → c + 1 ≤ L.address + L.value := by omega
  have hRawCol (j : ℕ) (hj : j < B) : j ≤ L.address + L.value := Nat.le_of_lt_succ hj
  have hRhs : wire L.depth L.address L.value L.live L.count L.padding advice i =
      if c < L.address then rawWire L.address L.value L.live L.count L.padding advice r (c + 1)
      else if c < L.address + L.depth then
        L.live * B + (r.testBit (L.depth - (c - L.address + 1))).toNat
      else if c - (L.address + L.depth) < B then
        rawWire L.address L.value L.live L.count L.padding advice r (c - (L.address + L.depth))
      else L.live * B := rfl
  wram_exec (disch := first | omega | (apply hRawCol; assumption) |
      (apply hf'.of_le; omega) | fits)
    [code, raw, readAdviceBit, timestamp, emitBit, arith, ha, hd, hB, hq, hk, haw, hi, hp, hl,
      hPin, hb, h0, h1, h2, hm, hDiv, hMod]
  all_goals try have hIn : r - L.padding < L.count := by omega
  all_goals try solve
    | rw [hLoadAddress _ (by assumption)]
      exact hFst _ _ (by assumption)
    | rw [hLoadValue _ (by assumption)]
      exact hSnd _ _ (by assumption)
  all_goals
    wram_simp (disch := omega) [hm, hRhs, rawWire, bit_nat, hLoadAddress, hLoadValue]
    split_ifs <;> first | rfl | (dsimp only [B, rawBits] at *; omega)

/-- Layout for the actual advice and timestamp substitution with chronological live records. -/
@[expose] def Layout.ofAdvice {a w : ℕ} (n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) (base : ℕ) : Layout :=
  let d := Nat.clog 2 (advice.length + n)
  ⟨d, a, w, n, advice.length, 2 ^ d - (advice.length + n), base⟩

/-- Typed advice words fit when the native generator carries both address and value widths. -/
theorem fits_adviceWords {a w W : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (ha : a ≤ W) (hw : w ≤ W) (j : ℕ) (hj : j < advice.length) :
    Fits W (adviceWords advice j).1 ∧ Fits W (adviceWords advice j).2 := by
  have h : adviceWords advice j = (advice[j].1.val, advice[j].2.val) := by
    simp [adviceWords, hj]
  rw [h]
  exact ⟨advice[j].1.isLt.trans_le (Nat.pow_le_pow_right (by decide) ha),
    advice[j].2.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw)⟩

/-- Each exact output reference of the real input substitution is available in 23 native steps. -/
theorem code_exec_substitution {a w : ℕ} (W n base : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (i : Fin (BitonicSort.arity (Nat.clog 2 (advice.length + n)) *
      eventBits (Nat.clog 2 (advice.length + n)) a w))
    (mem : ℕ → ℕ) (ha : a ≤ W) (hw : w ≤ W)
    (hAdvice : AdviceTape (.ofAdvice n advice base) (adviceWords advice) mem)
    (hFit : Fits W (bound (.ofAdvice n advice base) i.val)) :
    ∃ y, ExecWithin W code (initial (.ofAdvice n advice base) i.val mem) y 23 ∧
      y.mem = mem ∧ y.regs output = ((substitution n advice).outputs i).toNat := by
  obtain ⟨y, he, hm, hr⟩ := code_exec W (.ofAdvice n advice base) (adviceWords advice) i.val mem
    hAdvice (fits_adviceWords advice ha hw) hFit
  exact ⟨y, he, hm, hr.trans (wire_eq n advice i).symm⟩

private abbrev controls : Fin 21 ↪ Fin 45 := Fin.castAddEmb 24
private abbrev query : Fin 21 ↪ Fin 45 :=
  (Fin.natAddEmb 21 : Fin 21 ↪ Fin 42).trans (Fin.castAddEmb 3)

private abbrev target : Fin 45 := 42
private abbrev limit : Fin 45 := 43
private abbrev ptr : Fin 45 := 44

private def loadControls : Code .exact 45 := copyBank controls query target

private def storeResult : Code .exact 45 :=
  .seq (.op (.exactBin .add ptr target (controls pin))) <|
  .seq (.op (.store ptr (query output))) (.op (.exactBin .add (controls pin)
    (controls pin) (controls one)))

private def tapeStep : Code .exact 45 :=
  .seq loadControls (.seq (code.rename query) storeResult)

/-- A fixed native loop materializing one consecutive output-wire tape. -/
def tapeCode : Code .exact 45 := .loop (.lt (controls pin) limit) tapeStep

/-- Start at the first numbered wire and retain the interleaved advice table as read-only memory. -/
def tapeInitial (L : Layout) (base count : ℕ) (mem : ℕ → ℕ) : Data 45 :=
  ⟨Fin.append (initial L 0 mem).regs
    (Fin.append (fun _ : Fin 21 => 0) ![base, count, 0]), mem⟩

private def TapeState (x : Data 45) (L : Layout) (base next count : ℕ) : Prop :=
  x.comap controls = initial L next x.mem ∧ x.regs target = base ∧ x.regs limit = count

private theorem tapeInitial_state (L : Layout) (base count : ℕ) (mem : ℕ → ℕ) :
    TapeState (tapeInitial L base count mem) L base 0 count := by
  refine ⟨?_, rfl, rfl⟩
  ext j
  · exact Fin.append_left _ _ _
  · rfl

private theorem query_controls_ne (i j : Fin 21) : query i ≠ controls j := by
  intro h
  have he := congrArg Fin.val h
  change 21 + i.val = j.val at he
  omega

private theorem query_target_ne (i : Fin 21) : query i ≠ target := by
  intro h
  have he := congrArg Fin.val h
  change 21 + i.val = 42 at he
  omega

private theorem query_limit_ne (i : Fin 21) : query i ≠ limit := by
  intro h
  have he := congrArg Fin.val h
  change 21 + i.val = 43 at he
  omega

private theorem initial_advance (L : Layout) (i : ℕ) (mem : ℕ → ℕ) (j : Fin 21) :
    ((initial L i mem).set pin (i + 1)).regs j = (initial L (i + 1) mem).regs j := by
  fin_cases j <;> rfl

private theorem step_exec (w : ℕ) (L : Layout) (advice : ℕ → ℕ × ℕ)
    (base i count : ℕ) (x : Data 45) (hx : TapeState x L base i count)
    (hAdvice : AdviceTape L advice x.mem)
    (hWords : ∀ j < L.count, Fits w (advice j).1 ∧ Fits w (advice j).2)
    (hf : Fits w (bound L i)) (hNext : Fits w (i + 1)) (hDst : Fits w (base + i)) :
    ∃ y, ExecWithin w tapeStep x y 48 ∧ TapeState y L base (i + 1) count ∧
      y.mem = Function.update x.mem (base + i)
        (wire L.depth L.address L.value L.live L.count L.padding advice i) := by
  obtain ⟨hC, hBase, hCount⟩ := hx
  obtain ⟨u, hu, huMem, huRegs, huFrame⟩ :=
    copyBank_exec (B := .exact) controls query target query.injective
      (fun i j => (query_controls_ne j i).symm) w x
  have huQuery : u.comap query = initial L i x.mem := by
    rw [← hC]
    ext j
    · exact huRegs j
    · exact congrFun huMem j
  obtain ⟨v, hv, hvMem, hvOut⟩ := code_exec w L advice i x.mem hAdvice hWords hf
  let z := v.extend query u
  have hzExec : ExecWithin w (code.rename query) u z 23 := by
    rw [← huQuery] at hv
    exact hv.rename query.injective
  have hzMem : z.mem = x.mem := hvMem
  have hzFrame (j : Fin 45) (hj : ∀ k, query k ≠ j) : z.regs j = x.regs j := by
    change Function.extend query v.regs u.regs j = x.regs j
    rw [Function.extend_apply' _ _ _ (not_exists.mpr hj), huFrame j hj]
  have hzCtrl (j : Fin 21) : z.regs (controls j) = (initial L i x.mem).regs j := by
    rw [hzFrame _ (fun k => query_controls_ne k j)]
    exact congrFun (congrArg Data.regs hC) j
  have hzBase : z.regs target = base := (hzFrame _ query_target_ne).trans hBase
  have hzCount : z.regs limit = count := (hzFrame _ query_limit_ne).trans hCount
  have hzOut : z.regs (query output) =
      wire L.depth L.address L.value L.live L.count L.padding advice i := by
    have hView : z.comap query = v := Data.comap_extend query.injective _ _
    exact (congrFun (congrArg Data.regs hView) output).trans hvOut
  have hzPin : z.regs (controls pin) = i := hzCtrl pin
  have hzOne : z.regs (controls one) = 1 := hzCtrl one
  obtain ⟨y, hy, hYState, hYMem⟩ : ∃ y, ExecWithin w storeResult z y 3 ∧
      TapeState y L base (i + 1) count ∧
      y.mem = Function.update x.mem (base + i)
        (wire L.depth L.address L.value L.live L.count L.padding advice i) := by
    wram_exec [storeResult, hzPin, hzBase, hzOut, hzOne, hNext, hDst]
    refine ⟨⟨?_, hzBase, hzCount⟩, ?_⟩
    · ext j
      · change Function.update (Function.update z.regs ptr (base + i)) (controls pin) (i + 1)
          (controls j) = (initial L (i + 1) x.mem).regs j
        rw [← initial_advance L i x.mem]
        by_cases h : j = pin
        · subst j
          simp only [Function.update_self, Data.set_regs_self]
        · rw [Function.update_of_ne (fun e => h (controls.injective e)),
            Function.update_of_ne (show controls j ≠ ptr by
              intro he
              have hval := congrArg Fin.val he
              change j.val = 44 at hval
              omega),
            Data.set_regs_of_ne h, hzCtrl]
      · rfl
    · exact congrArg (fun m => Function.update m (base + i) _) hzMem
  exact ⟨y, hu.seq (hzExec.seq hy), hYState, hYMem⟩

/-- Whether each address of the advice table is outside the reserved output span. -/
def AdviceDisjoint (L : Layout) (base count : ℕ) : Prop :=
  ∀ a, L.adviceBase ≤ a → a < L.adviceBase + 2 * L.count →
    a < base ∨ base + count ≤ a

private theorem bound_mono (L : Layout) {i j : ℕ} (h : i ≤ j) : bound L i ≤ bound L j := by
  have hm := Nat.mul_le_mul_right (rawBits L.address L.value) h
  dsimp only [bound]
  omega

private theorem tape_suffix_exec (w : ℕ) (L : Layout) (advice : ℕ → ℕ × ℕ)
    (base remaining i : ℕ) (x : Data 45) (hx : TapeState x L base i (i + remaining))
    (hAdvice : AdviceTape L advice x.mem)
    (hWords : ∀ j < L.count, Fits w (advice j).1 ∧ Fits w (advice j).2)
    (hDisj : AdviceDisjoint L base (i + remaining))
    (hf : Fits w (bound L (i + remaining))) (hDst : Fits w (base + (i + remaining))) :
    ∃ y, ExecWithin w tapeCode x y (50 * remaining + 2) ∧
      (∀ j, i ≤ j → j < i + remaining → y.mem (base + j) =
        wire L.depth L.address L.value L.live L.count L.padding advice j) ∧
      ∀ a, a < base + i ∨ base + (i + remaining) ≤ a → y.mem a = x.mem a := by
  induction remaining generalizing i x with
  | zero =>
    have hi : x.regs (controls pin) = i := congrFun (congrArg Data.regs hx.1) pin
    refine ⟨x, ExecWithin.loop_exit ?_, fun j hLo hHi => ?_, fun _ _ => rfl⟩
    · simp only [Cond.Holds, hi, hx.2.2, Nat.add_zero, lt_irrefl, not_false_eq_true]
    · omega
  | succ remaining ih =>
    have hi : x.regs (controls pin) = i := congrFun (congrArg Data.regs hx.1) pin
    have hGuard : (Cond.lt (controls pin) limit).Holds x := by
      simp only [Cond.Holds, hi, hx.2.2]
      omega
    obtain ⟨z, hz, hzData, hzMem⟩ :=
      step_exec w L advice base i (i + (remaining + 1)) x hx hAdvice hWords
        (hf.of_le (bound_mono L (by omega))) (hDst.of_le (by omega)) (hDst.of_le (by omega))
    have hRecAdvice : AdviceTape L advice z.mem := by
      intro j hj
      have hEven := hDisj (L.adviceBase + 2 * j) (by omega) (by omega)
      have hOdd := hDisj (L.adviceBase + 2 * j + 1) (by omega) (by omega)
      have he : L.adviceBase + 2 * j ≠ base + i := by rcases hEven with h | h <;> omega
      have ho : L.adviceBase + 2 * j + 1 ≠ base + i := by rcases hOdd with h | h <;> omega
      rw [hzMem, Function.update_of_ne he, Function.update_of_ne ho]
      exact hAdvice j hj
    have hEnd : i + 1 + remaining = i + (remaining + 1) := by omega
    obtain ⟨y, hy, hImage, hFrame⟩ := ih (i + 1) z (hEnd ▸ hzData) hRecAdvice
      (hEnd ▸ hDisj) (hEnd ▸ hf) (hEnd ▸ hDst)
    refine ⟨y, (ExecWithin.loop_iter hGuard hz hy).mono (by omega), ?_, ?_⟩
    · intro j hj hHi
      by_cases h : j = i
      · subst j
        rw [hFrame _ (Or.inl (by omega)), hzMem, Function.update_self]
      · exact hImage j (by omega) (by omega)
    · intro a ha
      have hOutside : a < base + (i + 1) ∨ base + (i + 1 + remaining) ≤ a :=
        ha.imp (by omega) (by omega)
      have hNe : a ≠ base + i := by rcases ha with h | h <;> omega
      rw [hFrame a hOutside, hzMem, Function.update_of_ne hNe]

/-- The output-wire tape needs at most 50 instructions per reference plus a two-instruction exit.
Its writes occupy exactly the reserved tape, with all other cells framed. -/
theorem tape_exec (w : ℕ) (L : Layout) (advice : ℕ → ℕ × ℕ) (base count : ℕ)
    (mem : ℕ → ℕ) (hAdvice : AdviceTape L advice mem)
    (hWords : ∀ j < L.count, Fits w (advice j).1 ∧ Fits w (advice j).2)
    (hDisj : AdviceDisjoint L base count)
    (hf : Fits w (bound L count)) (hDst : Fits w (base + count)) :
    ∃ y, ExecWithin w tapeCode (tapeInitial L base count mem) y (50 * count + 2) ∧
      (∀ j < count, y.mem (base + j) =
        wire L.depth L.address L.value L.live L.count L.padding advice j) ∧
      ∀ a, a < base ∨ base + count ≤ a → y.mem a = mem a := by
  have hs : TapeState (tapeInitial L base count mem) L base 0 (0 + count) := by
    simpa only [Nat.zero_add] using tapeInitial_state L base count mem
  obtain ⟨y, he, himg, hframe⟩ := tape_suffix_exec w L advice base count 0 _ hs hAdvice hWords
    (by simpa only [Nat.zero_add] using hDisj) (by simpa only [Nat.zero_add] using hf)
    (by simpa only [Nat.zero_add] using hDst)
  refine ⟨y, he, fun j hj => himg j (Nat.zero_le _) (by simpa only [Nat.zero_add] using hj), ?_⟩
  intro a ha
  exact hframe a (by simpa only [Nat.add_zero, Nat.zero_add] using ha)

/-- The number of chronological memory-event pin positions. -/
@[expose] def pinCount (L : Layout) : ℕ :=
  BitonicSort.arity L.depth * eventBits L.depth L.address L.value

/-- The padded event index set has linear size in the advice and live record counts. -/
theorem pinCount_ofAdvice_le {a w : ℕ} (n base : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    let d := Nat.clog 2 (advice.length + n)
    pinCount (.ofAdvice n advice base) ≤
      2 * (advice.length + n + 1) * eventBits d a w := by
  intro d
  change BitonicSort.arity d * eventBits d a w ≤
    2 * (advice.length + n + 1) * eventBits d a w
  apply Nat.mul_le_mul_right
  rw [BitonicSort.arity_eq_two_pow]
  change 2 ^ Nat.clog 2 (advice.length + n) ≤ _
  generalize hd : Nat.clog 2 (advice.length + n) = m
  cases m with
  | zero => simp; omega
  | succ k =>
    have hk : k < Nat.clog 2 (advice.length + n) := hd ▸ Nat.lt_succ_self k
    have hPow := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).1 hk
    rw [Nat.pow_succ]
    omega

/-- Materialize the actual public memory-input circuit's output-wire references.
The advice input is the consecutive typed address/value table. -/
theorem tape_exec_substitution {a w : ℕ} (W n adviceBase dst : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (ha : a ≤ W) (hw : w ≤ W)
    (hAdvice : AdviceTape (.ofAdvice n advice adviceBase) (adviceWords advice) mem)
    (hDisj : AdviceDisjoint (.ofAdvice n advice adviceBase) dst
      (pinCount (.ofAdvice n advice adviceBase)))
    (hf : Fits W (bound (.ofAdvice n advice adviceBase) (pinCount (.ofAdvice n advice adviceBase))))
    (hDst : Fits W (dst + pinCount (.ofAdvice n advice adviceBase))) :
    let L := Layout.ofAdvice n advice adviceBase
    let count := pinCount L
    ∃ y, ExecWithin W tapeCode (tapeInitial L dst count mem) y (50 * count + 2) ∧
      (∀ i : Fin count, y.mem (dst + i.val) = ((substitution n advice).outputs i).toNat) ∧
      ∀ a, a < dst ∨ dst + count ≤ a → y.mem a = mem a := by
  dsimp only
  obtain ⟨y, he, hImage, hFrame⟩ := tape_exec W (.ofAdvice n advice adviceBase)
    (adviceWords advice) dst _ mem hAdvice (fits_adviceWords advice ha hw) hDisj hf hDst
  exact ⟨y, he, fun i => (hImage i.val i.isLt).trans (wire_eq n advice i).symm, hFrame⟩

end Cslib.WordRAM.Probe.InitialEvents.Native
