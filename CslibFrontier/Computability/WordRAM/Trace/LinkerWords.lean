/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Native linked processor words

The already generated endpoint tape has four physical words per link, giving the processor and
bit offset at each end. A fixed loop draws once per link and writes its bit to both slots. All
other cells, including exterior literals, stay as supplied by the literal template.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  two public clocks and counting a coefficient of the contraction][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

open Cslib.Probability BinaryChoice GuessFrame

/-- Physical processor and bit offset of a literal or link endpoint. -/
abbrev Slot (p n : ℕ) := Fin p × Fin n

/-- The paired positions of a well-formed wiring. Every occupied endpoint occurs once. -/
structure Diagram (p n links : ℕ) where
  /-- Both ends of every link occupy distinct processor slots. -/
  endpoint : (Fin links × Fin 2) ↪ Slot p n
  /-- The supplied literal at each unpaired slot. -/
  literal : Slot p n → Bool

/-- The row-major physical address of a bit in the processor rectangle. -/
@[expose] def address {p n : ℕ} (base : ℕ) (site : Slot p n) : ℕ :=
  base + site.1.val * n + site.2.val

/-- Each processor bit occupies a cell of the allocated rectangle. -/
theorem address_lt {p n : ℕ} (base : ℕ) (site : Slot p n) : address base site < base + p * n := by
  have hi := Nat.mul_le_mul_right n (Nat.succ_le_of_lt site.1.isLt)
  rw [Nat.succ_mul] at hi
  have hj := site.2.isLt
  unfold address
  omega

/-- Physical addresses distinguish the processor and bit coordinates. -/
theorem address_injective {p n : ℕ} (base : ℕ) :
    Function.Injective (address (p := p) (n := n) base) := by
  intro i j h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simp only [address] at h
  simp only [finProdFinEquiv_apply_val, Nat.mul_comm n]
  omega

/-- The wiring word seen by a signed processor under a global linker assignment. -/
noncomputable def word {p n links : ℕ} (D : Diagram p n links)
    (bits : BitString links) (i : Fin p) (j : Fin n) : Bool :=
  Function.extend D.endpoint (fun e => bits e.1) D.literal (i, j)

/-- The canonical physical tape of generated endpoint coordinates. -/
structure EndpointTape {p n links : ℕ} (D : Diagram p n links) (src : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The processor of an endpoint is the first word of its two-word record. -/
  processor : ∀ u : Fin links × Fin 2,
    mem (src + 4 * u.1.val + 2 * u.2.val) = (D.endpoint u).1.val
  /-- The literal bit offset is the second word. -/
  slot : ∀ u : Fin links × Fin 2,
    mem (src + 4 * u.1.val + 2 * u.2.val + 1) = (D.endpoint u).2.val

/-- Every unpaired slot is already supplied by the literal processor template. -/
@[expose] def LiteralTape {p n links : ℕ} (D : Diagram p n links) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ s, s ∉ Set.range D.endpoint → mem (address base s) = (D.literal s).toNat

/-- Fill the matched endpoint cells with their unique common bits, keeping all other cells. -/
noncomputable def install {p n links : ℕ} (D : Diagram p n links) (base : ℕ)
    (mem : ℕ → ℕ) (bits : BitString links) : ℕ → ℕ :=
  Function.extend (address base ∘ D.endpoint) (fun u => (bits u.1).toNat) mem

/-- Each physical processor word is the literal word of the signed contraction. -/
theorem install_word {p n links : ℕ} (D : Diagram p n links) (base : ℕ)
    (mem : ℕ → ℕ) (hlit : LiteralTape D base mem) (bits : BitString links) (i : Fin p) (j : Fin n) :
    install D base mem bits (address base (i, j)) = (word D bits i j).toNat := by
  classical
  by_cases h : (i, j) ∈ Set.range D.endpoint
  · obtain ⟨u, hu⟩ := h
    have hi := (address_injective base).comp D.endpoint.injective
    unfold word
    rw [← hu, install, show address base (D.endpoint u) = (address base ∘ D.endpoint) u from rfl,
      hi.extend_apply, D.endpoint.injective.extend_apply]
  · have ho : ¬∃ u, (address base ∘ D.endpoint) u = address base (i, j) := by
      rintro ⟨u, hu⟩
      exact h ⟨u, address_injective base hu⟩
    rw [install, Function.extend_apply' _ _ _ ho, word, Function.extend_apply' _ _ _ h]
    exact hlit _ h

/-- Endpoints sharing an address must write the bit of the same link. -/
private theorem slotValues {p n k : ℕ} {e : Fin k × Fin 2 → Slot p n}
    (he : Function.FactorsThrough Prod.fst e) (base : ℕ) (bits : BitString k) :
    Function.FactorsThrough (fun u => (bits u.1).toNat) (address base ∘ e) :=
  fun _ _ h => congrArg (fun i => (bits i).toNat) (he (address_injective base h))

private theorem installed_injective {p n k : ℕ} {e : Fin k × Fin 2 → Slot p n}
    (he : Function.FactorsThrough Prod.fst e) (base : ℕ) (mem : ℕ → ℕ) :
    Function.Injective fun bits : BitString k =>
      Function.extend (address base ∘ e) (fun u => (bits u.1).toNat) mem := by
  intro a b h
  funext i
  have hh := congrFun h ((address base ∘ e) (i, 0))
  dsimp only at hh
  rw [(slotValues he base a).extend_apply, (slotValues he base b).extend_apply] at hh
  exact (by decide : Function.Injective Bool.toNat) hh

/-- The complete assignment can be read back from either endpoint of every link. -/
theorem install_injective {p n links : ℕ} (D : Diagram p n links) (base : ℕ) (mem : ℕ → ℕ) :
    Function.Injective (install D base mem) :=
  installed_injective (D.endpoint.injective.factorsThrough Prod.fst) base mem

/-- Only linked endpoint cells can change. -/
theorem install_unlinked {p n links : ℕ} (D : Diagram p n links) (base : ℕ) (mem : ℕ → ℕ)
    (bits : BitString links) {a : ℕ} (h : a ∉ Set.range (address base ∘ D.endpoint)) :
    install D base mem bits a = mem a :=
  Function.extend_apply' _ _ _ h

private abbrev cursor : Fin 10 := 0
private abbrev remaining : Fin 10 := 1
private abbrev baseReg : Fin 10 := 2
private abbrev width : Fin 10 := 3
private abbrev zero : Fin 10 := 4
private abbrev one : Fin 10 := 5
private abbrev left : Fin 10 := 6
private abbrev right : Fin 10 := 7
private abbrev offset : Fin 10 := 8
private abbrev bit : Fin 10 := 9

private def readEndpoint (d : Fin 10) : Code .exact 10 := ram_exact[
  d ← *cursor; d ← d * width; cursor ← cursor + one; offset ← *cursor;
  d ← d + offset; d ← baseReg + d; cursor ← cursor + one ]

private def readPair : Code .exact 10 := .seq (readEndpoint left) (readEndpoint right)
private def putBit : Code .exact 10 := ram_exact[
  *left ← bit; *right ← bit; remaining ← remaining - one ]
private def draw : Code .exact 10 := .seq (.rand bit one) putBit
private def body : Code .exact 10 := .seq readPair draw

/-- Fixed program assigning a fair bit to every pair of slots in the prepared public wiring. -/
def code : Code .exact 10 := .loop (.lt zero remaining) body

/-- Native linker registers from the endpoint tape and the output rectangle. -/
@[expose] def initial (src links base n : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![src, links, base, n, 0, 1, 0, 0, 0, 0], mem⟩

/-- The linker program contains twenty-one flat instructions. -/
theorem code_size : code.size = 21 := by
  unfold code
  rfl

private structure State where
  cursor : ℕ
  remaining : ℕ
  left : ℕ
  right : ℕ
  offset : ℕ
  bit : ℕ
  mem : ℕ → ℕ

private def State.data (q : State) (base n : ℕ) : Data 10 :=
  ⟨![q.cursor, q.remaining, base, n, 0, 1, q.left, q.right, q.offset, q.bit], q.mem⟩

private def asState (x : Data 10) : State :=
  ⟨x.regs cursor, x.regs remaining, x.regs left, x.regs right, x.regs offset, x.regs bit, x.mem⟩

private theorem asState_data (q : State) (base n : ℕ) : asState (q.data base n) = q := by
  cases q
  rfl

private abbrev Pair (p n : ℕ) := Slot p n × Slot p n

private def Pair.slot {p n : ℕ} (a : Pair p n) (i : Fin 2) : Slot p n :=
  if i = 0 then a.1 else a.2

private def prepared {p n : ℕ} (q : State) (base : ℕ) (a : Pair p n) : State :=
  { q with
    cursor := q.cursor + 4
    left := address base a.1
    right := address base a.2
    offset := a.2.2.val }

private def writeState (q : State) (b : Bool) : State :=
  { q with
    remaining := q.remaining - 1
    bit := b.toNat
    mem := Function.update (Function.update q.mem q.left b.toNat) q.right b.toNat }

private def step {p n : ℕ} (q : State) (base : ℕ) (a : Pair p n) (b : Bool) : State :=
  writeState (prepared q base a) b

private theorem readPair_exec {p n w base : ℕ} (q : State) (a : Pair p n)
    (hsrc : Fits w (q.cursor + 4)) (hfit : Fits w (base + p * n))
    (h0 : q.mem q.cursor = a.1.1.val) (h1 : q.mem (q.cursor + 1) = a.1.2.val)
    (h2 : q.mem (q.cursor + 2) = a.2.1.val) (h3 : q.mem (q.cursor + 3) = a.2.2.val) :
    Exec w readPair (q.data base n) ((prepared q base a).data base n) 14 := by
  have hleft := hfit.of_le (address_lt base a.1).le
  have hright := hfit.of_le (address_lt base a.2).le
  have hl : Fits w (a.1.1.val * n + a.1.2.val) := hleft.of_le (by unfold address; omega)
  have hr : Fits w (a.2.1.val * n + a.2.2.val) := hright.of_le (by unfold address; omega)
  have hmulL := hl.of_le (Nat.le_add_right (a.1.1.val * n) a.1.2.val)
  have hmulR := hr.of_le (Nat.le_add_right (a.2.1.val * n) a.2.2.val)
  have hc1 : Fits w (q.cursor + 1) := hsrc.of_le (by omega)
  have hc2 : Fits w (q.cursor + 2) := hsrc.of_le (by omega)
  have hc3 : Fits w (q.cursor + 3) := hsrc.of_le (by omega)
  have hp2 : q.cursor + 1 + 1 = q.cursor + 2 := by omega
  have hp3 : q.cursor + 2 + 1 = q.cursor + 3 := by omega
  have hp4 : q.cursor + 3 + 1 = q.cursor + 4 := by omega
  have hla : Fits w (base + (a.1.1.val * n + a.1.2.val)) := by
    simpa only [address, Nat.add_assoc] using hleft
  have hra : Fits w (base + (a.2.1.val * n + a.2.2.val)) := by
    simpa only [address, Nat.add_assoc] using hright
  have ho : (![q.cursor, q.remaining, base, n, 0, 1, q.left, q.right, q.offset, q.bit] :
      Fin 10 → ℕ) one = 1 := rfl
  have hw : (![q.cursor, q.remaining, base, n, 0, 1, q.left, q.right, q.offset, q.bit] :
      Fin 10 → ℕ) width = n := rfl
  have hb : (![q.cursor, q.remaining, base, n, 0, 1, q.left, q.right, q.offset, q.bit] :
      Fin 10 → ℕ) baseReg = base := rfl
  refine WP.Exact.exec ?_
  wram_exec [readPair, readEndpoint, State.data, ho, hw, hb, h0, h1, h2, h3,
    hmulL, hmulR, hl, hr, hla, hra, hc1, hc2, hc3, hsrc, hp2, hp3, hp4]
  · apply Data.ext
    · funext i
      fin_cases i <;>
        first
        | rfl
        | exact (Nat.add_assoc base (a.1.1.val * n) a.1.2.val).symm
        | exact (Nat.add_assoc base (a.2.1.val * n) a.2.2.val).symm
    · rfl

private theorem putBit_exec {w base n : ℕ} (q : State) (b : Bool)
    (hp : 0 < q.remaining) (hc : Fits w q.remaining) :
    Exec w putBit ((q.data base n).set bit b.toNat) ((writeState q b).data base n) 3 := by
  have hsub := hc.of_le (Nat.sub_le q.remaining 1)
  refine WP.Exact.exec ?_
  wram_exec [putBit, State.data, hsub, (by omega : 1 ≤ q.remaining)]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  · exact Nat.succ_le_of_lt hp

private theorem draw_exec {w base n : ℕ} (q : State) (h₁ : Fits w 1)
    (hp : 0 < q.remaining) (hc : Fits w q.remaining) :
    ExecRand w draw (q.data base n)
      ((fun b : Fin 2 => ((writeState q (finTwoEquiv b)).data base n, 4)) <$>
        ProbComp.unifFin 1) := by
  let x := q.data base n
  let m : ProbComp (Data 10 × ℕ) := do
    let b ← ProbComp.unifFin 1
    pure (x.set bit b.val, 1)
  let next (y : Data 10) : ProbComp (Data 10 × ℕ) :=
    pure ((writeState q (decide (y.regs bit = 1))).data base n, 3)
  have hdraw : ExecRand (B := .exact) w (.rand bit one) x m := ExecRand.rand h₁
  have hstep (a : Data 10 × ℕ) (ha : a ∈ m.support) : ExecRand w putBit a.1 (next a.1) := by
    obtain ⟨b, _, hb⟩ := OracleComp.mem_supportWith_bind_iff.mp ha
    have he := OracleComp.eq_of_mem_supportWith_pure hb
    subst a
    have hval : (finTwoEquiv b).toNat = b.val := by fin_cases b <;> rfl
    have htest : decide ((x.set bit b.val).regs bit = 1) = finTwoEquiv b := by
      fin_cases b <;> rfl
    simp only [next, htest]
    rw [← hval]
    exact (putBit_exec q (finTwoEquiv b) hp hc).execRand
  have hrun := ExecRand.seq (m₂ := next) hdraw hstep
  unfold draw
  convert hrun using 1
  simp only [m, next, ← bind_pure_comp, bind_assoc, pure_bind]
  apply congrArg (fun k => ProbComp.unifFin 1 >>= k)
  funext b
  fin_cases b <;> rfl

private def Pair.row {p n : ℕ} (a : Pair p n) : Fin 4 → ℕ :=
  ![a.1.1.val, a.1.2.val, a.2.1.val, a.2.2.val]

private theorem body_exec {p n w base : ℕ} (q : State) (a : Pair p n)
    (hp : 0 < q.remaining) (hc : Fits w q.remaining)
    (hsrc : Fits w (q.cursor + 4)) (hfit : Fits w (base + p * n))
    (hin : ∀ f : Fin 4, q.mem (q.cursor + f.val) = a.row f) :
    ExecRand w body (q.data base n)
      ((fun b : Fin 2 => ((step q base a (finTwoEquiv b)).data base n, 18)) <$>
        ProbComp.unifFin 1) := by
  have h₁ : Fits w 1 := hsrc.of_le (by omega)
  have hread := readPair_exec q a hsrc hfit (hin 0) (hin 1) (hin 2) (hin 3)
  have h := hread.seqRand (draw_exec (base := base) (n := n) (prepared q base a) h₁ hp hc)
  unfold body
  convert h using 1
  simp only [Functor.map_map, step]

private def finish {p n : ℕ} (q : State) (base : ℕ) : {k : ℕ} →
    (Fin k → Pair p n) → BitString k → State
  | 0, _, _ => q
  | _ + 1, pairs, bits => finish (step q base (pairs 0) (bits 0)) base
      (pairs ∘ Fin.succ) (bits ∘ Fin.succ)

private theorem finish_cons {p n k : ℕ} (q : State) (base : ℕ) (pairs : Fin (k + 1) → Pair p n)
    (b : Bool) (bits : BitString k) :
    finish q base pairs (Fin.cons b bits) =
      finish (step q base (pairs 0) b) base (pairs ∘ Fin.succ) bits := by
  simp only [finish, Fin.cons_zero]
  rfl

private theorem step_mem {p n : ℕ} (q : State) (base : ℕ) (a : Pair p n) (b : Bool)
    {j : ℕ} (h₀ : j ≠ address base a.1) (h₁ : j ≠ address base a.2) :
    (step q base a b).mem j = q.mem j := by
  simp only [step, writeState, prepared, Function.update_of_ne h₀, Function.update_of_ne h₁]

private theorem loop_exec {p n w base k : ℕ} (q : State) (pairs : Fin k → Pair p n)
    (hcount : q.remaining = k) (hsep : q.cursor + 4 * k ≤ base) (hfit : Fits w (base + p * n))
    (hin : ∀ (i : Fin k) (f : Fin 4), q.mem (q.cursor + 4 * i.val + f.val) = (pairs i).row f) :
    ExecRand w code (q.data base n)
      ((fun bits => ((finish q base pairs bits).data base n, 20 * k + 2)) <$>
        PackedWords.orderedBits k) := by
  induction k generalizing q with
  | zero =>
    have hstop : ¬(Cond.lt zero remaining).Holds (q.data base n) := by
      change ¬ 0 < q.remaining
      omega
    simpa only [code, PackedWords.orderedBits_zero, finish, map_pure, Nat.mul_zero, Nat.zero_add]
      using (ExecRand.loop_exit (body := body) hstop)
  | succ k ih =>
    have hgo : (Cond.lt zero remaining).Holds (q.data base n) := by
      change 0 < q.remaining
      omega
    have hc : Fits w q.remaining := hfit.of_le (by omega)
    have hs : Fits w (q.cursor + 4) := hfit.of_le (by omega)
    have hrow (f : Fin 4) : q.mem (q.cursor + f.val) = (pairs 0).row f := by
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] using hin 0 f
    have hbody := body_exec q (pairs 0) hgo hc hs hfit hrow
    let next (x : Data 10) := (fun bits =>
      ((finish (asState x) base (pairs ∘ Fin.succ) bits).data base n, 20 * k + 2)) <$>
        PackedWords.orderedBits k
    have h := ExecRand.loop_iter (ml := next) hgo hbody (by
      intro z hz
      obtain ⟨b, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
      simp only [next, asState_data]
      let q' := step q base (pairs 0) (finTwoEquiv b)
      have hnext : q'.cursor = q.cursor + 4 := rfl
      have hremain : q'.remaining = k := by
        change q.remaining - 1 = k
        omega
      have hsep' : q'.cursor + 4 * k ≤ base := by rw [hnext]; omega
      refine ih q' (pairs ∘ Fin.succ) hremain hsep' ?_
      intro i f
      rw [hnext]
      have hj : q.cursor + 4 + 4 * i.val + f.val < base := by
        have h := i.isLt
        have hf := f.isLt
        omega
      rw [step_mem _ _ _ _ (by unfold address; omega) (by unfold address; omega)]
      have hi := hin i.succ f
      rw [Fin.val_succ] at hi
      simpa only [Function.comp_apply,
        show q.cursor + 4 * (i.val + 1) = q.cursor + 4 + 4 * i.val by omega] using hi)
    unfold code
    convert h using 1
    simp only [PackedWords.orderedBits_succ, next, ← bind_pure_comp, bind_assoc, pure_bind,
      asState_data, finish_cons]
    apply congrArg (fun h => ProbComp.unifFin 1 >>= h)
    funext b
    apply congrArg (fun h => PackedWords.orderedBits k >>= h)
    funext bits
    congr 2
    omega

private def locations {p n k : ℕ} (base : ℕ) (pairs : Fin k → Pair p n)
    (u : Fin k × Fin 2) : ℕ := address base ((pairs u.1).slot u.2)

private theorem step_read {p n : ℕ} (q : State) (base : ℕ) (a : Pair p n) (b : Bool)
    (f : Fin 2) : (step q base a b).mem (address base (a.slot f)) = b.toNat := by
  fin_cases f
  · change Function.update (Function.update q.mem (address base a.1) b.toNat)
      (address base a.2) b.toNat (address base a.1) = b.toNat
    by_cases h : address base a.1 = address base a.2
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_self]
  · change Function.update (Function.update q.mem (address base a.1) b.toNat)
      (address base a.2) b.toNat (address base a.2) = b.toNat
    rw [Function.update_self]

private theorem finish_spec {p n k : ℕ} (q : State) (base : ℕ)
    (pairs : Fin k → Pair p n) (bits : BitString k)
    (hd : ∀ u v, locations base pairs u = locations base pairs v → u.1 = v.1) :
    (∀ u, (finish q base pairs bits).mem (locations base pairs u) = (bits u.1).toNat) ∧
      ∀ j, (∀ u, j ≠ locations base pairs u) → (finish q base pairs bits).mem j = q.mem j := by
  induction k generalizing q with
  | zero => exact ⟨fun u => Fin.elim0 u.1, fun _ _ => rfl⟩
  | succ k ih =>
    let q' := step q base (pairs 0) (bits 0)
    have hdisj : ∀ u v, locations base (pairs ∘ Fin.succ) u = locations base (pairs ∘ Fin.succ) v →
        u.1 = v.1 := by
      intro u v h
      exact Fin.succ_injective _ (hd (u.1.succ, u.2) (v.1.succ, v.2) h)
    obtain ⟨hread, hframe⟩ := ih q' (pairs ∘ Fin.succ) (bits ∘ Fin.succ) hdisj
    constructor
    · rintro ⟨i, f⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · have hne (u : Fin k × Fin 2) : locations base pairs (0, f) ≠
            locations base (pairs ∘ Fin.succ) u := by
          intro he
          exact Fin.succ_ne_zero _ (hd (0, f) (u.1.succ, u.2) he).symm
        exact (hframe _ hne).trans (step_read q base (pairs 0) (bits 0) f)
      · exact hread (j, f)
    · intro j hj
      exact (hframe j (fun u => hj (u.1.succ, u.2))).trans
        (step_mem q base (pairs 0) (bits 0) (hj (0, 0)) (hj (0, 1)))

private def pairsOf {p n k : ℕ} (e : Fin k × Fin 2 → Slot p n) (i : Fin k) : Pair p n :=
  (e (i, 0), e (i, 1))

private theorem locations_pairsOf {p n k : ℕ} (e : Fin k × Fin 2 → Slot p n) (base : ℕ) :
    locations base (pairsOf e) = address base ∘ e := by
  funext ⟨i, f⟩
  fin_cases f <;> rfl

private theorem finish_mem {p n k : ℕ} {e : Fin k × Fin 2 → Slot p n}
    (he : Function.FactorsThrough Prod.fst e) (q : State) (base : ℕ) (bits : BitString k) :
    (finish q base (pairsOf e) bits).mem =
      Function.extend (address base ∘ e) (fun u => (bits u.1).toNat) q.mem := by
  have hd : ∀ u v, locations base (pairsOf e) u = locations base (pairsOf e) v → u.1 = v.1 := by
    rw [locations_pairsOf]
    exact fun _ _ h => he (address_injective base h)
  obtain ⟨hread, hframe⟩ := finish_spec q base (pairsOf e) bits hd
  rw [locations_pairsOf] at hread hframe
  funext j
  by_cases h : j ∈ Set.range (address base ∘ e)
  · obtain ⟨u, rfl⟩ := h
    rw [hread, (slotValues he base bits).extend_apply]
  · rw [Function.extend_apply' _ _ _ h]
    exact hframe j (fun u hu => h ⟨u, hu.symm⟩)

/-- Twenty ticks per link and two final loop-exit ticks. -/
@[expose] def ticks (links : ℕ) : ℕ := 20 * links + 2

private theorem exec_slots {p n links : ℕ} (e : Fin links × Fin 2 → Slot p n)
    (he : Function.FactorsThrough Prod.fst e) (w src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 4 * links ≤ base) (hfit : Fits w (base + p * n))
    (hproc : ∀ u, mem (src + 4 * u.1.val + 2 * u.2.val) = (e u).1.val)
    (hslot : ∀ u, mem (src + 4 * u.1.val + 2 * u.2.val + 1) = (e u).2.val) :
    ExecRandLaw w code (initial src links base n mem)
      (fun y => ∀ j, j ∉ Set.range (address base ∘ e) → y.mem j = mem j)
      (ticks links) links (·.mem)
      ((PMF.uniformOfFintype (BitString links)).map fun bits =>
        Function.extend (address base ∘ e) (fun u => (bits u.1).toNat) mem) ∧
    AtDepth links (codeComp w code (initial src links base n mem)) := by
  let q : State := ⟨src, links, 0, 0, 0, 0, mem⟩
  let obs (bits : BitString links) := ((finish q base (pairsOf e) bits).data base n, ticks links)
  let m := obs <$> PackedWords.orderedBits links
  have hin (i : Fin links) (f : Fin 4) :
      mem (src + 4 * i.val + f.val) = (pairsOf e i).row f := by
    fin_cases f
    · change mem (src + 4 * i.val) = (e (i, 0)).1.val
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] using hproc (i, 0)
    · change mem (src + 4 * i.val + 1) = (e (i, 0)).2.val
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] using hslot (i, 0)
    · exact hproc (i, 1)
    · exact hslot (i, 1)
  have hr : ExecRand w code (initial src links base n mem) m :=
    loop_exec q (pairsOf e) rfl hsep hfit hin
  have hd : AtDepth links m := (PackedWords.orderedBits_depth links).map obs
  refine ⟨⟨m, hr, PackedWords.orderedBits_map_bounded links obs, ?_, ?_⟩,
    hr.codeComp_eq.symm ▸ hd⟩
  · intro z hz
    obtain ⟨bits, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    refine ⟨fun j hj => ?_, le_rfl⟩
    change (finish q base (pairsOf e) bits).mem j = mem j
    rw [finish_mem he]
    exact Function.extend_apply' _ _ _ hj
  · simp only [m, Functor.map_map, ProbComp.eval_map, PackedWords.orderedBits_eval, obs, State.data,
      finish_mem he, q]

/-- The native program draws exactly once per link. Its memory law has one occurrence per
assignment and every cell outside the linked endpoints is preserved. -/
theorem exec {p n links : ℕ} (D : Diagram p n links) (w src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 4 * links ≤ base) (hfit : Fits w (base + p * n))
    (htape : EndpointTape D src mem) :
    ExecRandLaw w code (initial src links base n mem)
      (fun y => ∀ j, j ∉ Set.range (address base ∘ D.endpoint) → y.mem j = mem j)
      (ticks links) links (·.mem)
      ((PMF.uniformOfFintype (BitString links)).map (install D base mem)) ∧
    AtDepth links (codeComp w code (initial src links base n mem)) :=
  exec_slots D.endpoint (D.endpoint.injective.factorsThrough Prod.fst) w src base mem
    hsep hfit htape.processor htape.slot

/-- Inputs are word-sized under the physical endpoint and counter bounds. -/
theorem initial_fits {p n links w : ℕ} (src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 4 * links ≤ base) (hfit : Fits w (base + p * n))
    (hn : Fits w n) (h₁ : Fits w 1) (i : Fin 10) :
    Fits w ((initial src links base n mem).regs i) := by
  have hs : Fits w src := hfit.of_le (by omega)
  have hk : Fits w links := hfit.of_le (by omega)
  have hb : Fits w base := hfit.of_le (by omega)
  have hz := fits_zero w
  fin_cases i <;> first | exact hs | exact hk | exact hb | exact hz | exact h₁ | exact hn

end Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

end
