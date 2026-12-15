/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-! # One fair choice per selected physical exterior slot -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.ExteriorChoices

open Cslib.Probability BinaryChoice LinkerWords GuessFrame

/-- One processor ordinal and one bit offset per selected exterior slot. -/
def SiteTape {p n k : ℕ} (sites : Fin k → Slot p n) (src : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i, mem (src + 2 * i.val) = (sites i).1.val ∧
    mem (src + 2 * i.val + 1) = (sites i).2.val

private abbrev cursor : Fin 9 := 0
private abbrev remaining : Fin 9 := 1
private abbrev baseReg : Fin 9 := 2
private abbrev width : Fin 9 := 3
private abbrev zero : Fin 9 := 4
private abbrev one : Fin 9 := 5
private abbrev target : Fin 9 := 6
private abbrev offset : Fin 9 := 7
private abbrev digit : Fin 9 := 8

private def readSite : Code .exact 9 := ram_exact[
  target ← *cursor; cursor ← cursor + one; offset ← *cursor; cursor ← cursor + one;
  target ← target * width; target ← baseReg + target; target ← target + offset ]

private def put : Code .exact 9 := ram_exact[*target ← digit; remaining ← remaining - one]
private def body : Code .exact 9 := .seq readSite (.seq (.rand digit one) put)

/-- A fixed native loop draws one bit and writes it to each decoded physical slot. -/
def code : Code .exact 9 := .loop (.lt zero remaining) body

/-- The compiled assignment loop has thirteen instructions. -/
theorem code_size : code.size = 13 := by rfl

private structure State where
  cursor : ℕ
  remaining : ℕ
  target : ℕ
  offset : ℕ
  digit : ℕ
  mem : ℕ → ℕ

private def State.data (q : State) (base n : ℕ) : Data 9 :=
  ⟨![q.cursor, q.remaining, base, n, 0, 1, q.target, q.offset, q.digit], q.mem⟩

private def asState (x : Data 9) : State :=
  ⟨x.regs cursor, x.regs remaining, x.regs target, x.regs offset, x.regs digit, x.mem⟩

private theorem asState_data (q : State) (base n : ℕ) : asState (q.data base n) = q := by
  cases q
  rfl

/-- The site table remains separate from the processor rectangle during the draw. -/
@[expose] def initial (src k base n : ℕ) (mem : ℕ → ℕ) : Data 9 :=
  ⟨![src, k, base, n, 0, 1, 0, 0, 0], mem⟩

private def readState {p n : ℕ} (q : State) (base : ℕ) (s : Slot p n) : State :=
  {q with cursor := q.cursor + 2, target := address base s, offset := s.2.val}

private def putState (q : State) (b : Bool) : State :=
  { q with
    remaining := q.remaining - 1
    digit := b.toNat
    mem := Function.update q.mem q.target b.toNat }

private def step {p n : ℕ} (q : State) (base : ℕ) (s : Slot p n) (b : Bool) : State :=
  putState (readState q base s) b

private theorem readSite_exec {p n w base : ℕ} (q : State) (s : Slot p n)
    (hsrc : Fits w (q.cursor + 2)) (hbox : Fits w (base + p * n))
    (h0 : q.mem q.cursor = s.1.val) (h1 : q.mem (q.cursor + 1) = s.2.val) :
    Exec w readSite (q.data base n) ((readState q base s).data base n) 7 := by
  have hc : Fits w (q.cursor + 1) := hsrc.of_le (by omega)
  have hstep : q.cursor + 1 + 1 = q.cursor + 2 := by omega
  have ha := hbox.of_le (address_lt base s).le
  have hp : Fits w (s.1.val * n) := ha.of_le (by unfold address; omega)
  have hb : Fits w (base + s.1.val * n) := ha.of_le (by unfold address; omega)
  have hf : Fits w (base + s.1.val * n + s.2.val) := ha
  have ho : (![q.cursor, q.remaining, base, n, 0, 1, q.target, q.offset, q.digit] :
      Fin 9 → ℕ) one = 1 := rfl
  have hw : (![q.cursor, q.remaining, base, n, 0, 1, q.target, q.offset, q.digit] :
      Fin 9 → ℕ) width = n := rfl
  have hbase : (![q.cursor, q.remaining, base, n, 0, 1, q.target, q.offset, q.digit] :
      Fin 9 → ℕ) baseReg = base := rfl
  refine WP.Exact.exec ?_
  wram_exec [readSite, State.data, ho, hw, hbase, hc, hsrc, hstep, hf, hp, hb, h0, h1]
  apply Data.ext
  · funext j
    fin_cases j <;> rfl
  · rfl

private theorem put_exec {w base n : ℕ} (q : State) (b : Bool)
    (hp : 0 < q.remaining) (hc : Fits w q.remaining) :
    Exec w put ((q.data base n).set digit b.toNat) ((putState q b).data base n) 2 := by
  have hsub := hc.of_le (Nat.sub_le q.remaining 1)
  refine WP.Exact.exec ?_
  have ho : (![q.cursor, q.remaining, base, n, 0, 1, q.target, q.offset, q.digit] :
      Fin 9 → ℕ) one = 1 := rfl
  wram_exec [put, State.data, hsub, ho, (by omega : 1 ≤ q.remaining)]
  · apply Data.ext
    · funext j
      fin_cases j <;> rfl
    · rfl

private theorem draw_exec {w base n : ℕ} (q : State) (h₁ : Fits w 1)
    (hp : 0 < q.remaining) (hc : Fits w q.remaining) :
    ExecRand w (.seq (.rand digit one) put) (q.data base n)
      ((fun b : Fin 2 => ((putState q (finTwoEquiv b)).data base n, 3)) <$>
        ProbComp.unifFin 1) := by
  let x := q.data base n
  let m : ProbComp (Data 9 × ℕ) := do
    let b ← ProbComp.unifFin 1
    pure (x.set digit b.val, 1)
  let next (y : Data 9) : ProbComp (Data 9 × ℕ) :=
    pure ((putState q (decide (y.regs digit = 1))).data base n, 2)
  have hr : ExecRand (B := .exact) w (.rand digit one) x m := ExecRand.rand h₁
  have hs (z : Data 9 × ℕ) (hz : z ∈ m.support) : ExecRand w put z.1 (next z.1) := by
    obtain ⟨b, _, hb⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    have he := OracleComp.eq_of_mem_supportWith_pure hb
    subst z
    fin_cases b
    · exact (put_exec q false hp hc).execRand
    · exact (put_exec q true hp hc).execRand
  convert ExecRand.seq (m₂ := next) hr hs using 1
  simp only [m, next, ← bind_pure_comp, bind_assoc, pure_bind]
  apply congrArg (fun k => ProbComp.unifFin 1 >>= k)
  funext b
  fin_cases b <;> rfl

private theorem body_exec {p n w base : ℕ} (q : State) (s : Slot p n)
    (hp : 0 < q.remaining) (hc : Fits w q.remaining)
    (hsrc : Fits w (q.cursor + 2)) (hbox : Fits w (base + p * n))
    (h0 : q.mem q.cursor = s.1.val) (h1 : q.mem (q.cursor + 1) = s.2.val) :
    ExecRand w body (q.data base n)
      ((fun b : Fin 2 => ((step q base s (finTwoEquiv b)).data base n, 10)) <$>
        ProbComp.unifFin 1) := by
  have h₁ : Fits w 1 := hsrc.of_le (by omega)
  have h := (readSite_exec q s hsrc hbox h0 h1).seqRand
    (draw_exec (base := base) (n := n) (readState q base s) h₁ hp hc)
  unfold body
  convert h using 1
  simp only [Functor.map_map, step]

private def finish {p n : ℕ} (q : State) (base : ℕ) : {k : ℕ} →
    (Fin k → Slot p n) → BitString k → State
  | 0, _, _ => q
  | _ + 1, sites, bits => finish (step q base (sites 0) (bits 0)) base
      (sites ∘ Fin.succ) (bits ∘ Fin.succ)

private theorem finish_cons {p n k : ℕ} (q : State) (base : ℕ) (sites : Fin (k + 1) → Slot p n)
    (b : Bool) (bits : BitString k) :
    finish q base sites (Fin.cons b bits) =
      finish (step q base (sites 0) b) base (sites ∘ Fin.succ) bits := by
  simp only [finish, Fin.cons_zero]
  rfl

/-- Twelve ticks per site and two final loop-exit instructions. -/
@[expose] def ticks (k : ℕ) : ℕ := 12 * k + 2

private theorem loop_exec {p n w base k : ℕ} (q : State) (sites : Fin k → Slot p n)
    (hc : q.remaining = k) (hsep : q.cursor + 2 * k ≤ base ∨ base + p * n ≤ q.cursor)
    (hsrc : Fits w (q.cursor + 2 * k)) (hbox : Fits w (base + p * n))
    (hin : SiteTape sites q.cursor q.mem) :
    ExecRand w code (q.data base n)
      ((fun bits => ((finish q base sites bits).data base n, ticks k)) <$>
        PackedWords.orderedBits k) := by
  induction k generalizing q with
  | zero =>
    have hstop : ¬(Cond.lt zero remaining).Holds (q.data base n) := by
      change ¬ 0 < q.remaining
      omega
    simpa only [code, PackedWords.orderedBits_zero, finish, map_pure, ticks, Nat.mul_zero,
      Nat.zero_add] using (ExecRand.loop_exit (body := body) hstop)
  | succ k ih =>
    have hgo : (Cond.lt zero remaining).Holds (q.data base n) := by
      change 0 < q.remaining
      omega
    have hsize : Fits w q.remaining := hsrc.of_le (by omega)
    obtain ⟨h0, h1⟩ := hin 0
    have hbody := body_exec q (sites 0) hgo hsize (hsrc.of_le (by omega)) hbox
      (by simpa using h0) (by simpa using h1)
    let next (x : Data 9) := (fun bits =>
      ((finish (asState x) base (sites ∘ Fin.succ) bits).data base n, ticks k)) <$>
        PackedWords.orderedBits k
    have hr := ExecRand.loop_iter (ml := next) hgo hbody (by
      intro z hz
      obtain ⟨b, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
      simp only [next, asState_data]
      let q' := step q base (sites 0) (finTwoEquiv b)
      have hs : q'.cursor = q.cursor + 2 := rfl
      have hb := address_lt base (sites 0)
      have hl : base ≤ address base (sites 0) := by unfold address; omega
      refine ih q' (sites ∘ Fin.succ) (by change q.remaining - 1 = k; omega)
        (hsep.imp (by rw [hs]; omega) (by rw [hs]; omega))
        (hsrc.of_le (by rw [hs]; omega)) ?_
      intro i
      have hi := i.isLt
      have haddr : q'.cursor + 2 * i.val = q.cursor + 2 * i.succ.val := by
        rw [hs, Fin.val_succ]
        omega
      have hne₀ : q'.cursor + 2 * i.val ≠ address base (sites 0) := by
        rw [hs]
        rcases hsep with h | h <;> omega
      have hne₁ : q'.cursor + 2 * i.val + 1 ≠ address base (sites 0) := by
        rw [hs]
        rcases hsep with h | h <;> omega
      change Function.update q.mem (address base (sites 0)) (finTwoEquiv b).toNat
          (q'.cursor + 2 * i.val) = _ ∧
        Function.update q.mem (address base (sites 0)) (finTwoEquiv b).toNat
          (q'.cursor + 2 * i.val + 1) = _
      rw [Function.update_of_ne hne₀, Function.update_of_ne hne₁, haddr]
      exact hin i.succ)
    unfold code
    convert hr using 1
    simp only [PackedWords.orderedBits_succ, next, ← bind_pure_comp, bind_assoc, pure_bind,
      asState_data, finish_cons]
    apply congrArg (fun h => ProbComp.unifFin 1 >>= h)
    funext b
    apply congrArg (fun h => PackedWords.orderedBits k >>= h)
    funext bits
    congr 2
    simp only [ticks]
    omega

/-- The physical exterior image for one ordered vector of fair choices. -/
noncomputable def install {p n k : ℕ} (sites : Fin k → Slot p n) (base : ℕ)
    (mem : ℕ → ℕ) (bits : BitString k) : ℕ → ℕ :=
  Function.extend (address base ∘ sites) (Bool.toNat ∘ bits) mem

private theorem finish_mem {p n k : ℕ} (q : State) (sites : Fin k → Slot p n) (base : ℕ)
    (hi : Function.Injective sites) (bits : BitString k) :
    (finish q base sites bits).mem = install sites base q.mem bits := by
  classical
  induction k generalizing q with
  | zero =>
    funext j
    exact (Function.extend_apply' _ _ _ (fun ⟨i, _⟩ => Fin.elim0 i)).symm
  | succ k ih =>
    let q' := step q base (sites 0) (bits 0)
    change (finish q' base (sites ∘ Fin.succ) (bits ∘ Fin.succ)).mem = _
    rw [ih q' _ (hi.comp (Fin.succ_injective _))]
    let f : Fin (k + 1) → ℕ := fun i => address base (sites i)
    let g : Fin k → ℕ := fun i => f i.succ
    have hf : Function.Injective f := (address_injective base).comp hi
    have hg : Function.Injective g := hf.comp (Fin.succ_injective _)
    funext j
    change Function.extend g (Bool.toNat ∘ (bits ∘ Fin.succ)) q'.mem j =
      Function.extend f (Bool.toNat ∘ bits) q.mem j
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hf.extend_apply]
      induction i using Fin.cases with
      | zero =>
        have hzero : ¬ ∃ i, g i = f 0 := by
          rintro ⟨i, he⟩
          exact Fin.succ_ne_zero _ (hf he)
        rw [Function.extend_apply' (f := g) _ _ _ hzero]
        exact Function.update_self _ _ _
      | succ i => exact hg.extend_apply _ _ i
    · have ht : ¬ ∃ i, g i = j := fun ⟨i, he⟩ => hj ⟨i.succ, he⟩
      have hne : j ≠ f 0 := fun he => hj ⟨0, he.symm⟩
      rw [Function.extend_apply' (f := g) _ _ _ ht, Function.extend_apply' (f := f) _ _ _ hj]
      exact Function.update_of_ne hne _ _

/-- Exactly one independent fair choice is used per distinct site. The law is the
assignment of those bits to their physical cells with every other cell preserved. -/
theorem exec {p n k : ℕ} (sites : Fin k ↪ Slot p n) (W src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 2 * k ≤ base ∨ base + p * n ≤ src)
    (hsrc : Fits W (src + 2 * k)) (hbox : Fits W (base + p * n)) (hin : SiteTape sites src mem) :
    ExecRandLaw W code (initial src k base n mem)
      (fun y => ∀ j, j ∉ Set.range (address base ∘ sites) → y.mem j = mem j)
      (ticks k) k (·.mem)
      ((PMF.uniformOfFintype (BitString k)).map (install sites base mem)) ∧
    AtDepth k (codeComp W code (initial src k base n mem)) := by
  let q : State := ⟨src, k, 0, 0, 0, mem⟩
  let obs (bits : BitString k) := ((finish q base sites bits).data base n, ticks k)
  let m := obs <$> PackedWords.orderedBits k
  have hr : ExecRand W code (initial src k base n mem) m :=
    loop_exec q sites rfl hsep hsrc hbox hin
  have hd : AtDepth k m := (PackedWords.orderedBits_depth k).map obs
  refine ⟨⟨m, hr, PackedWords.orderedBits_map_bounded k obs, ?_, ?_⟩, hr.codeComp_eq.symm ▸ hd⟩
  · rintro z hz
    obtain ⟨bits, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    refine ⟨fun j hj => ?_, le_rfl⟩
    change (finish q base sites bits).mem j = mem j
    rw [finish_mem q sites base sites.injective, install, Function.extend_apply' _ _ _ hj]
  · simp only [m, Functor.map_map, ProbComp.eval_map, PackedWords.orderedBits_eval, obs,
      State.data, finish_mem q sites base sites.injective, q]

/-- The observed bit at a selected cell is exactly the bit drawn for that cell. -/
theorem install_read {p n k : ℕ} (sites : Fin k ↪ Slot p n) (base : ℕ)
    (mem : ℕ → ℕ) (bits : BitString k) (i : Fin k) :
    install sites base mem bits (address base (sites i)) = (bits i).toNat :=
  ((address_injective base).comp sites.injective).extend_apply _ _ _

/-- Reading back the assigned exterior cells gives a uniform bit vector with exactly
one native branch choice per observed bit. -/
theorem exec_read {p n k : ℕ} (sites : Fin k ↪ Slot p n) (W src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 2 * k ≤ base ∨ base + p * n ≤ src)
    (hsrc : Fits W (src + 2 * k)) (hbox : Fits W (base + p * n)) (hin : SiteTape sites src mem) :
    ExecRandLaw W code (initial src k base n mem)
      (fun y => ∀ j, j ∉ Set.range (address base ∘ sites) → y.mem j = mem j)
      (ticks k) k (fun y i => decide (y.mem (address base (sites i)) = 1))
      (PMF.uniformOfFintype (BitString k)) ∧
    AtDepth k (codeComp W code (initial src k base n mem)) := by
  obtain ⟨he, hd⟩ := exec sites W src base mem hsep hsrc hbox hin
  let read (mem : ℕ → ℕ) (i : Fin k) := decide (mem (address base (sites i)) = 1)
  refine ⟨(he.map read).congr_law ?_, hd⟩
  rw [PMF.map_comp]
  have hfun : read ∘ install sites base mem = id := by
    funext bits i
    change decide (install sites base mem bits (address base (sites i)) = 1) = bits i
    rw [install_read]
    cases bits i <;> rfl
  rw [hfun, PMF.map_id]

end Cslib.WordRAM.RegisterTrace.Compiler.ExteriorChoices

end
