/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.Resolve
public import CslibFrontier.Computability.WordRAM.Trace.BinaryPathCount
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dynamically guess a packed word interval

A fixed native loop samples each word one bit at a time, least significant bit first,
and stores the assembled word directly in the next cell. Every native choice is binary;
the width and the word count are caller data.
-/

public section

namespace Cslib.WordRAM.GuessFrame.PackedWords

open Cslib.Probability RegisterTrace.BinaryChoice

private noncomputable def repeated {α : Type} (coin : ProbComp α) :
    (n : ℕ) → ProbComp (Fin n → α)
  | 0 => pure (fun i => Fin.elim0 i)
  | n + 1 => do
    let x ← coin
    let xs ← repeated coin n
    pure (Fin.cons x xs)

private theorem repeated_depth {α : Type} {coin : ProbComp α} {d : ℕ}
    (h : AtDepth d coin) (n : ℕ) : AtDepth (d * n) (repeated coin n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    rw [Nat.mul_succ]
    simpa only [repeated, Nat.add_comm] using
      h.bindMap (fun _ _ => ih) (fun x xs => Fin.cons (α := fun _ : Fin (n + 1) => α) x xs)

private theorem repeated_eval {α : Type} [Fintype α] [Nonempty α] {coin : ProbComp α}
    (h : coin.eval = PMF.uniformOfFintype α) (n : ℕ) :
    (repeated coin n).eval = PMF.uniformOfFintype (Fin n → α) := by
  induction n with
  | zero =>
    rw [repeated, ProbComp.eval_pure]
    ext x
    have he : x = (fun i => Fin.elim0 i) := Subsingleton.elim ..
    simp [he, PMF.uniformOfFintype_apply]
  | succ n ih =>
    simp only [repeated, ProbComp.eval_bind, ProbComp.eval_pure, h, ih]
    symm
    rw [← PMF.uniformOfFintype_map_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => α)),
      ← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp [PMF.map, Function.comp_def, Fin.consEquiv]

private theorem depth_bounded {α : Type} {m : ProbComp α} {d : ℕ} (h : AtDepth d m) :
    m.IsQueryBounded d := by
  induction h with
  | pure a => exact .pure a 0
  | @bit n next _ ih =>
    simpa only [Nat.add_comm] using (ProbComp.isQueryBounded_unifFin 1).bind ih

private noncomputable def fairBit : ProbComp Bool := finTwoEquiv <$> ProbComp.unifFin 1

private theorem fairBit_depth : AtDepth 1 fairBit := by
  have h : AtDepth 1 (ProbComp.unifFin 1) := by
    simpa only [bind_pure] using
      (AtDepth.bit (n := 0) (fun b => pure b) fun b => .pure b)
  exact h.map finTwoEquiv

private theorem fairBit_eval : fairBit.eval = PMF.uniformOfFintype Bool := by
  rw [fairBit, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.uniformOfFintype_map_equiv]

/-- The ordered native fair requests shared by dynamic binary frame writers. -/
noncomputable def orderedBits (n : ℕ) : ProbComp (BitString n) := repeated fairBit n

/-- No requests are needed for the empty bit vector. -/
@[simp] theorem orderedBits_zero : orderedBits 0 = pure (fun i => Fin.elim0 i) := by
  unfold orderedBits repeated
  rfl

/-- A first binary request precedes all requests for the remaining ordered bits. -/
theorem orderedBits_succ (n : ℕ) : orderedBits (n + 1) = (do
    let b ← ProbComp.unifFin 1
    let bs ← orderedBits n
    pure (Fin.cons (finTwoEquiv b) bs)) := by
  simp only [orderedBits, repeated, fairBit, ← bind_pure_comp, bind_assoc, pure_bind]

/-- Every branch uses exactly the designated number of fair requests. -/
theorem orderedBits_depth (n : ℕ) : AtDepth n (orderedBits n) := by
  simpa only [orderedBits, Nat.one_mul] using repeated_depth fairBit_depth n

/-- The ordered requests produce the uniform law on literal bit vectors. -/
theorem orderedBits_eval (n : ℕ) : (orderedBits n).eval = PMF.uniformOfFintype (BitString n) :=
  repeated_eval fairBit_eval n

/-- Deterministically reinterpreting the choices spends no additional requests. -/
theorem orderedBits_map_bounded {α : Type} (n : ℕ) (f : BitString n → α) :
    (f <$> orderedBits n).IsQueryBounded n := depth_bounded ((orderedBits_depth n).map f)

private abbrev cursor : Fin 8 := 0
private abbrev remaining : Fin 8 := 1
private abbrev width : Fin 8 := 2
private abbrev zero : Fin 8 := 3
private abbrev one : Fin 8 := 4
private abbrev index : Fin 8 := 5
private abbrev value : Fin 8 := 6
private abbrev digit : Fin 8 := 7

private def stepBit : Code .exact 8 := ram_exact[
  digit ← digit <<< index; value ← value + digit; index ← index + one; digit ← zero ]

private def bitBody : Code .exact 8 := .seq (.rand digit one) stepBit
private def bitLoop : Code .exact 8 := .loop (.lt index width) bitBody

private def reset : Code .exact 8 := ram_exact[index ← zero; value ← zero]
private def put : Code .exact 8 := ram_exact[
  *cursor ← value; cursor ← cursor + one; remaining ← remaining - one ]
private def wordBody : Code .exact 8 := .seq reset (.seq bitLoop put)

/-- Guess as many binary words as requested. The code is independent of all input dimensions. -/
def code : Code .exact 8 := .loop (.lt zero remaining) wordBody

/-- Initial cursor, total word count and native word width. -/
@[expose] def initial (w base words : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![base, words, w, 0, 1, 0, 0, 0], mem⟩

/-- The fixed writer has sixteen flat instructions. -/
theorem code_size : code.size = 16 := by
  unfold code
  rfl

private structure State where
  cursor : ℕ
  remaining : ℕ
  index : ℕ
  value : ℕ
  mem : ℕ → ℕ

private def State.data (q : State) (w : ℕ) : Data 8 :=
  ⟨![q.cursor, q.remaining, w, 0, 1, q.index, q.value, 0], q.mem⟩

private def asState (q : Data 8) : State :=
  ⟨q.regs cursor, q.regs remaining, q.regs index, q.regs value, q.mem⟩

private theorem asState_data (q : State) (w : ℕ) : asState (q.data w) = q := by
  cases q
  rfl

private def appendBit (q : State) (b : Bool) : State :=
  { q with index := q.index + 1, value := q.value + b.toNat * 2 ^ q.index }

private theorem appendBit_lt (q : State) (b : Bool) (hv : q.value < 2 ^ q.index) :
    (appendBit q b).value < 2 ^ (appendBit q b).index := by
  change q.value + b.toNat * 2 ^ q.index < 2 ^ (q.index + 1)
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul, Nat.add_zero,
    pow_succ] <;> omega

private theorem stepBit_exec {w : ℕ} (q : State) (b : Bool)
    (hi : q.index < w) (hv : q.value < 2 ^ q.index) :
    Exec w stepBit ((q.data w).set digit b.toNat) ((appendBit q b).data w) 4 := by
  have hmon : q.index + 1 ≤ w := by omega
  have hsum : Fits w (q.value + b.toNat * 2 ^ q.index) :=
    (appendBit_lt q b hv).trans_le (Nat.pow_le_pow_right (by decide) hmon)
  have hshift := hsum.of_le (Nat.le_add_left (b.toNat * 2 ^ q.index) q.value)
  have hidx : Fits w (q.index + 1) := Nat.lt_two_pow_self.trans_le'
    (show q.index + 1 ≤ w by omega)
  refine WP.Exact.exec ?_
  wram_exec [stepBit, State.data, Nat.shiftLeft_eq, hshift, hsum, hidx]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

private theorem bitBody_exec_of_step {w d : ℕ} (q : State) (h₁ : Fits w 1)
    (hstepBit : ∀ b : Bool, Exec w stepBit ((q.data d).set digit b.toNat)
      ((appendBit q b).data d) 4) :
    ExecRand w bitBody (q.data d) ((fun b => ((appendBit q b).data d, 5)) <$> fairBit) := by
  have hbit (b : Fin 2) : (finTwoEquiv b).toNat = b.val := by fin_cases b <;> rfl
  let x := q.data d
  let m : ProbComp (Data 8 × ℕ) := do
    let b ← ProbComp.unifFin 1
    pure (x.set digit b.val, 1)
  have hdraw : ExecRand (B := .exact) w (.rand digit one) x m := ExecRand.rand h₁
  have hstep (a : Data 8 × ℕ) (ha : a ∈ m.support) :
      ExecRand w stepBit a.1 (pure ((appendBit q (decide (a.1.regs digit = 1))).data d, 4)) := by
    obtain ⟨b, _, hb⟩ := OracleComp.mem_supportWith_bind_iff.mp ha
    have he := OracleComp.eq_of_mem_supportWith_pure hb
    subst a
    have hb : decide ((x.set digit b.val).regs digit = 1) = finTwoEquiv b := by
      fin_cases b <;> rfl
    rw [hb, ← hbit b]
    exact (hstepBit (finTwoEquiv b)).execRand
  have hrun := ExecRand.seq (m₂ := fun y =>
    pure ((appendBit q (decide (y.regs digit = 1))).data d, 4)) hdraw hstep
  unfold bitBody
  convert hrun using 1
  simp only [fairBit, m, ← bind_pure_comp, bind_assoc, pure_bind]
  apply congrArg (fun k => ProbComp.unifFin 1 >>= k)
  funext b
  fin_cases b <;> rfl

private theorem bitBody_exec {w : ℕ} (q : State)
    (h₁ : Fits w 1) (hi : q.index < w) (hv : q.value < 2 ^ q.index) :
    ExecRand w bitBody (q.data w) ((fun b => ((appendBit q b).data w, 5)) <$> fairBit) := by
  exact bitBody_exec_of_step q h₁ fun b => stepBit_exec q b hi hv

private def takeBits (q : State) {d : ℕ} (bits : BitString d) : State :=
  { q with
    index := q.index + d
    value := q.value + 2 ^ q.index * (BitString.equivFin d bits).val }

private theorem takeBits_cons (q : State) (b : Bool) {d : ℕ} (bits : BitString d) :
    takeBits q (Fin.cons b bits) = takeBits (appendBit q b) bits := by
  have hi : q.index + (d + 1) = q.index + 1 + d := by omega
  have hv : q.value + 2 ^ q.index * (BitString.equivFin (d + 1) (Fin.cons b bits)).val =
      (q.value + b.toNat * 2 ^ q.index) + 2 ^ (q.index + 1) * (BitString.equivFin d bits).val := by
    rw [BitString.val_equivFin_cons, pow_succ]
    ring
  simp only [takeBits, appendBit, hi, hv]

private theorem takeBits_zero (q : State) (bits : BitString 0) : takeBits q bits = q := by
  cases q
  simp [takeBits]

private theorem bitLoop_exec_of_body {w d : ℕ} (k : ℕ) (q : State)
    (hw : q.index + k = d) (hv : q.value < 2 ^ q.index)
    (hbody : ∀ a : State, a.index < d → a.value < 2 ^ a.index →
      ExecRand w bitBody (a.data d) ((fun b => ((appendBit a b).data d, 5)) <$> fairBit)) :
    ExecRand w bitLoop (q.data d)
      ((fun bits => ((takeBits q bits).data d, 7 * k + 2)) <$> repeated fairBit k) := by
  induction k generalizing q with
  | zero =>
    have hstop : ¬(Cond.lt index width).Holds (q.data d) := by
      change ¬q.index < d
      omega
    simpa only [bitLoop, repeated, map_pure, takeBits_zero, Nat.mul_zero, Nat.zero_add] using
      (ExecRand.loop_exit (body := bitBody) hstop)
  | succ k ih =>
    have hi : q.index < d := by omega
    have hgo : (Cond.lt index width).Holds (q.data d) := hi
    let next (a : Data 8) :=
      (fun bits => ((takeBits (asState a) bits).data d, 7 * k + 2)) <$> repeated fairBit k
    have h := ExecRand.loop_iter (ml := next) hgo (hbody q hi hv) (by
      intro z hz
      obtain ⟨b, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
      simp only [next, asState_data]
      exact ih (appendBit q b) (by dsimp [appendBit]; omega) (appendBit_lt q b hv))
    unfold bitLoop
    convert h using 1
    simp only [repeated, next, ← bind_pure_comp, bind_assoc, pure_bind, asState_data, takeBits_cons]
    apply congrArg (fun k => fairBit >>= k)
    funext b
    apply congrArg (fun j => repeated fairBit k >>= j)
    funext bits
    congr 2
    omega

private theorem bitLoop_exec {w : ℕ} (d : ℕ) (q : State)
    (hw : q.index + d = w) (hv : q.value < 2 ^ q.index) :
    ExecRand w bitLoop (q.data w)
      ((fun bits => ((takeBits q bits).data w, 7 * d + 2)) <$> repeated fairBit d) := by
  refine bitLoop_exec_of_body d q hw hv fun a hi ha => ?_
  exact bitBody_exec a (Nat.one_lt_two_pow_iff.mpr (by omega)) hi ha

private def resetState (q : State) : State := { q with index := 0, value := 0 }

private theorem reset_exec {w : ℕ} (q : State) :
    Exec w reset (q.data w) ((resetState q).data w) 2 := by
  refine WP.Exact.exec ?_
  wram_exec [reset, State.data]
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private def written (q : State) : State :=
  { q with
    cursor := q.cursor + 1
    remaining := q.remaining - 1
    mem := Function.update q.mem q.cursor q.value }

private theorem written_exec {w : ℕ} (q : State) (hp : 0 < q.remaining)
    (hc : Fits w (q.cursor + 1)) (hr : Fits w q.remaining) :
    Exec w put (q.data w) ((written q).data w) 3 := by
  have hsub := hr.of_le (Nat.sub_le q.remaining 1)
  refine WP.Exact.exec ?_
  wram_exec [put, State.data, hc, hsub, (by omega : 1 ≤ q.remaining)]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

private def wordState (q : State) {w : ℕ} (bits : BitString w) : State :=
  written (takeBits (resetState q) bits)

private theorem wordState_mem (q : State) {w : ℕ} (bits : BitString w) :
    (wordState q bits).mem = Function.update q.mem q.cursor (BitString.equivFin w bits).val := by
  simp [wordState, written, takeBits, resetState]

private theorem wordBody_exec {w : ℕ} (q : State) (hp : 0 < q.remaining)
    (hcap : Fits w (q.cursor + q.remaining)) :
    ExecRand w wordBody (q.data w)
      ((fun bits => ((wordState q bits).data w, 7 * w + 7)) <$> repeated fairBit w) := by
  have hc : Fits w (q.cursor + 1) := hcap.of_le (by omega)
  have hr : Fits w q.remaining := hcap.of_le (by omega)
  let next (x : Data 8) : ProbComp (Data 8 × ℕ) := pure ((written (asState x)).data w, 3)
  have hinner := bitLoop_exec (w := w) w (resetState q)
    (by simp [resetState]) (by simp [resetState])
  have hseq := ExecRand.seq (m₂ := next) hinner (by
    intro a ha
    obtain ⟨bits, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ha
    simp only [next, asState_data]
    exact (written_exec (takeBits (resetState q) bits) hp hc hr).execRand)
  have hrun := (reset_exec q).seqRand hseq
  unfold wordBody
  convert hrun using 1
  simp only [next, ← bind_pure_comp, bind_assoc, pure_bind, asState_data, wordState]
  apply congrArg (fun k => repeated fairBit w >>= k)
  funext bits
  congr 2
  omega

private def wordsState (q : State) {w : ℕ} : {count : ℕ} → (Fin count → BitString w) → State
  | 0, _ => q
  | _ + 1, words => wordsState (wordState q (words 0)) (words ∘ Fin.succ)

private theorem wordsState_cons (q : State) {w count : ℕ} (b : BitString w)
    (bs : Fin count → BitString w) :
    wordsState q (Fin.cons b bs) = wordsState (wordState q b) bs := by
  simp only [wordsState, Fin.cons_zero]
  rfl

private theorem wordsLoop_exec_of_body {w d : ℕ} (count : ℕ) (q : State)
    (hc : q.remaining = count) (hcap : Fits w (q.cursor + count))
    (hstep : ∀ a : State, 0 < a.remaining → Fits w (a.cursor + a.remaining) →
      ExecRand w wordBody (a.data d)
        ((fun bits => ((wordState a bits).data d, 7 * d + 7)) <$> repeated fairBit d)) :
    ExecRand w code (q.data d)
      ((fun bits => ((wordsState q bits).data d, (7 * d + 9) * count + 2)) <$>
        repeated (repeated fairBit d) count) := by
  induction count generalizing q with
  | zero =>
    have hstop : ¬(Cond.lt zero remaining).Holds (q.data d) := by
      change ¬0 < q.remaining
      omega
    simpa only [code, repeated, wordsState, map_pure, Nat.mul_zero, Nat.zero_add] using
      (ExecRand.loop_exit (body := wordBody) hstop)
  | succ k ih =>
    have hgo : (Cond.lt zero remaining).Holds (q.data d) := by
      change 0 < q.remaining
      omega
    have hbody := hstep q hgo (hc ▸ hcap)
    let next (x : Data 8) :=
      (fun bits => ((wordsState (asState x) bits).data d, (7 * d + 9) * k + 2)) <$>
        repeated (repeated fairBit d) k
    have hr := ExecRand.loop_iter (ml := next) hgo hbody (by
      intro z hz
      obtain ⟨bits, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
      simp only [next, asState_data]
      exact ih (wordState q bits) (by change q.remaining - 1 = k; omega)
        (hcap.of_le (show q.cursor + 1 + k ≤ q.cursor + (k + 1) by omega)))
    unfold code
    convert hr using 1
    simp only [repeated, next, ← bind_pure_comp, bind_assoc, pure_bind, asState_data,
      wordsState_cons]
    apply congrArg (fun h => repeated fairBit d >>= h)
    funext bits
    apply congrArg (fun h => repeated (repeated fairBit d) k >>= h)
    funext rest
    rw [Nat.mul_succ]
    congr 2
    omega

private theorem wordsLoop_exec {w : ℕ} (count : ℕ) (q : State)
    (hc : q.remaining = count) (hcap : Fits w (q.cursor + count)) :
    ExecRand w code (q.data w)
      ((fun bits => ((wordsState q bits).data w, (7 * w + 9) * count + 2)) <$>
        repeated (repeated fairBit w) count) := by
  exact wordsLoop_exec_of_body count q hc hcap wordBody_exec

private theorem wordsState_spec {w n : ℕ} (q : State) (bits : Fin n → BitString w) :
    (∀ i : Fin n,
      (wordsState q bits).mem (q.cursor + i.val) = (BitString.equivFin w (bits i)).val) ∧
      ∀ j, j < q.cursor ∨ q.cursor + n ≤ j → (wordsState q bits).mem j = q.mem j := by
  induction n generalizing q with
  | zero => exact ⟨fun i => Fin.elim0 i, fun _ _ => rfl⟩
  | succ n ih =>
    let a := wordState q (bits 0)
    obtain ⟨ha, hframe⟩ := ih a (bits ∘ Fin.succ)
    change (∀ i : Fin (n + 1), (wordsState a (bits ∘ Fin.succ)).mem (q.cursor + i.val) =
      (BitString.equivFin w (bits i)).val) ∧ _
    have hcursor : a.cursor = q.cursor + 1 := rfl
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero, Nat.add_zero]
        rw [hframe _ (Or.inl (by omega)), wordState_mem, Function.update_self]
      · have hh := ha j
        rw [hcursor] at hh
        simpa only [Fin.val_succ, Function.comp_apply,
          show q.cursor + 1 + j.val = q.cursor + (j.val + 1) by omega] using hh
    · intro j hj
      rw [show wordsState q bits = wordsState a (bits ∘ Fin.succ) from rfl,
        hframe _ (by rw [hcursor]; omega), wordState_mem, Function.update_of_ne (by omega)]

/-- The physical memory resulting from a particular array of guessed words. -/
@[expose] def install {w n : ℕ} (mem : ℕ → ℕ) (base : ℕ) (bits : Fin n → BitString w) : ℕ → ℕ :=
  ScratchInput.installPrefix mem (fun i => if hi : i < n then
    (BitString.equivFin w (bits ⟨i, hi⟩)).val else 0) base n

/-- The writer stores each string using the numbering of `BitString.equivFin`. -/
@[simp] theorem install_read {w n : ℕ} (mem : ℕ → ℕ) (base : ℕ) (bits : Fin n → BitString w)
    (i : Fin n) : install mem base bits (base + i.val) = (BitString.equivFin w (bits i)).val := by
  rw [install, ScratchInput.installPrefix_read i.isLt]
  simp only [i.isLt, ↓reduceDIte]

/-- No cell outside the packed interval is modified. -/
theorem install_outside {w n : ℕ} (mem : ℕ → ℕ) (base : ℕ) (bits : Fin n → BitString w)
    {j : ℕ} (h : j < base ∨ base + n ≤ j) : install mem base bits j = mem j :=
  ScratchInput.installPrefix_outside h

/-- Installing words of at most the machine width keeps every cell within the word. -/
theorem install_fits {w d n : ℕ} (hd : d ≤ w) (mem : ℕ → ℕ) (base : ℕ)
    (bits : Fin n → BitString d) (hmem : ∀ j, Fits w (mem j)) (j : ℕ) :
    Fits w (install mem base bits j) := by
  by_cases h : j < base ∨ base + n ≤ j
  · rw [install_outside _ _ _ h]
    exact hmem j
  · let i : Fin n := ⟨j - base, by omega⟩
    have hj : j = base + i.val := by dsimp [i]; omega
    rw [hj, install_read]
    exact (BitString.equivFin d (bits i)).isLt.trans_le (Nat.pow_le_pow_right (by decide) hd)

/-- Two distinct raw guess arrays give distinct physical certificate memories. -/
theorem install_injective {w n : ℕ} (mem : ℕ → ℕ) (base : ℕ) :
    Function.Injective (install (w := w) (n := n) mem base) := by
  intro a b hh
  funext i
  apply (BitString.equivFin w).injective
  apply Fin.ext
  simpa only [install_read] using congrFun hh (base + i.val)

private theorem wordsState_mem {w n : ℕ} (q : State) (bits : Fin n → BitString w) :
    (wordsState q bits).mem = install q.mem q.cursor bits := by
  obtain ⟨hread, hframe⟩ := wordsState_spec q bits
  funext j
  by_cases h : j < q.cursor ∨ q.cursor + n ≤ j
  · rw [hframe j h, install_outside _ _ _ h]
  · let i : Fin n := ⟨j - q.cursor, by omega⟩
    have hi : j = q.cursor + i.val := by dsimp [i]; omega
    rw [hi, hread i, install_read]

/-- Worst-case clock of the fixed packed-word generator. -/
@[expose] def ticks (w count : ℕ) : ℕ := (7 * w + 9) * count + 2

private theorem law_of_draw (w d base n : ℕ) (mem : ℕ → ℕ) :
    let q : State := ⟨base, n, 0, 0, mem⟩
    let m := (fun bits => ((wordsState q bits).data d, ticks d n)) <$>
      repeated (repeated fairBit d) n
    ExecRand w code (initial d base n mem) m →
    ExecRandLaw w code (initial d base n mem)
      (fun y => ∀ j, j < base ∨ base + n ≤ j → y.mem j = mem j)
      (ticks d n) (d * n) (·.mem)
      ((PMF.uniformOfFintype (Fin n → BitString d)).map (install mem base)) ∧
    AtDepth (d * n) (codeComp w code (initial d base n mem)) := by
  intro q m he
  have hw : AtDepth d (repeated fairBit d) := by
    simpa only [Nat.one_mul] using repeated_depth fairBit_depth d
  have hdepth : AtDepth (d * n) m := (repeated_depth hw n).map _
  refine ⟨⟨m, he, depth_bounded hdepth, ?_, ?_⟩, he.codeComp_eq.symm ▸ hdepth⟩
  · intro z hz
    obtain ⟨bits, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    exact ⟨fun j hj => (wordsState_spec q bits).2 j hj, le_rfl⟩
  · simp only [m, Functor.map_map, ProbComp.eval_map,
      repeated_eval (repeated_eval fairBit_eval d) n, State.data, wordsState_mem, q]

/-- The generator has exactly one fair draw for every word digit. Its final memory is the uniform
pushforward over all bit-string arrays and has no other supported outcomes. -/
theorem exec (w base n : ℕ) (mem : ℕ → ℕ) (hfit : Fits w (base + n)) :
    ExecRandLaw w code (initial w base n mem)
      (fun y => ∀ j, j < base ∨ base + n ≤ j → y.mem j = mem j)
      (ticks w n) (w * n) (·.mem)
      ((PMF.uniformOfFintype (Fin n → BitString w)).map (install mem base)) ∧
    AtDepth (w * n) (codeComp w code (initial w base n mem)) := by
  apply law_of_draw
  exact wordsLoop_exec n ⟨base, n, 0, 0, mem⟩ rfl hfit

/-- When the binary request word fits, all initialized writer registers fit as well. -/
theorem initial_fits (w base n : ℕ) (mem : ℕ → ℕ) (h : Fits w (base + n)) (h₁ : Fits w 1)
    (i : Fin 8) : Fits w ((initial w base n mem).regs i) := by
  have hb : Fits w base := h.of_le (by omega)
  have hn : Fits w n := h.of_le (by omega)
  have hw : Fits w w := Nat.lt_two_pow_self
  have hz := fits_zero w
  fin_cases i <;> first | exact hb | exact hn | exact hw | exact hz | exact h₁

end Cslib.WordRAM.GuessFrame.PackedWords

end
