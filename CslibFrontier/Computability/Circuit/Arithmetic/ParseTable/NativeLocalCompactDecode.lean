/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDecodePolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalOwnersRoot
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Compact local recipe decoding without width-indexed tables

`LocalDecodeIteration.lean` stores every realized leaf `StageData` / `CopyStageData` and width
table in `LocalHead`, making the head grow as `(W + 1) ^ D_T` with unary widths `W ≈ m ^ (1 / 20)`.
Once summed over all terminal vertices, that exceeds the short-clock budget `small`.

This module defines a **compact head** (`Recipe.CompactHead`) whose encoding size is independent
of unary `W`:

* `Recipe.CompactReg`: nine primitive binary arithmetic instructions (`word`, binary `const`,
  `sum`, `balanced`, `gridCopies`, `gridDir`, `linear`, `mul`, `sub`). Every register value is
  computed in binary (`encNat`) and capped by `bound = root ^ 10` (`root ≈ m ^ (1 / 40)`), so
  no width tables are stored and adversarial inputs cannot blow up bit lengths.
* `Recipe.CompactCatalog`: the fixed `O_T(1)` table of grid shapes and scalar indices that
  depends only on the compressor `T` (fixed before `n`, hence zero bits in each job).
* `Recipe.CompactOp`: postfix recipe operations whose leaves hold only structural routing indices
  and register indices (`CompactPiece`, `CompactStageSpec`, `CompactCopyStageSpec`).
* `Recipe.decodeCompactRecipe`: runs `runCompactRegs`, materializes each leaf into a singleton
  `Recipe.TOp` using unary fuel `root ^ 10`, and invokes the existing `Recipe.evalOps`.

## Main results

* `Recipe.computableInPolyTime_decodeCompactRecipe`: decoding a compact head is polynomial-time
  in the unary fuel `root`, the encoded compact head, and the halo bits.
* `Recipe.computableInPolyTime_compactLocalVerdict`: the full local job verdict (compact decode
  + owner plan + root-clock owner check + binary witness cap) is polynomial-time.
* `Recipe.length_eCompactHead_le`: the encoded compact head has size polynomial in the number of
  registers/ops, structural indices, and **binary** bit-length of `.const` widths (no unary `W`).
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Universal

/-! ### Helper combinators -/

/-- Maximum element of a list of naturals, defaulting to `0`. -/
def listMax (xs : List ℕ) : ℕ :=
  xs.foldl max 0

theorem listMax_le_of_forall {xs : List ℕ} {b : ℕ} (h : ∀ x ∈ xs, x ≤ b) : listMax xs ≤ b := by
  have go : ∀ (acc : ℕ) (l : List ℕ), acc ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max acc ≤ b := by
    intro acc l hacc hl
    induction l generalizing acc with
    | nil => exact hacc
    | cons a l ih =>
      exact ih (max acc a) (max_le hacc (hl a List.mem_cons_self))
        fun x hx => hl x (List.mem_cons_of_mem a hx)
  exact go 0 xs (Nat.zero_le b) h

/-- Polynomial-time binary maximum of two naturals. -/
theorem binary_max : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
    (encProd encNat encNat) encNat := by
  have h := binary_le.ite (snd encNat encNat) (fst encNat encNat)
  convert h using 1
  funext ⟨a, b⟩
  by_cases hab : a ≤ b <;> simp [hab]
  omega

/-- Polynomial-time binary minimum of two naturals. -/
theorem binary_min : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
    (encProd encNat encNat) encNat := by
  have h := binary_le.ite (fst encNat encNat) (snd encNat encNat)
  convert h using 1
  funext ⟨a, b⟩
  by_cases hab : a ≤ b <;> simp [hab]
  omega

/-- Binary minimum of two computed binary naturals. -/
theorem binary_min' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => min (f x) (g x)) encIn encNat :=
  binary_min.comp (hf.prod hg)

/-- Maximum of a list of binary naturals is polynomial-time. -/
theorem computableInPolyTime_listMax :
    ComputableInPolyTime listMax (encList encNat) encNat := by
  have h := foldl' (encA := encNat) (encL := encList encNat) (encB := encNat)
    (list := id) (init := fun _ => 0) (step := max) id' (const 0) binary_max
    (B := fun l => (encList encNat l).length) .self (fun l i _ => by
      have hmax : (l.take i).foldl max 0 ≤ (l.take i).sum := by
        have go : ∀ (acc : ℕ) (xs : List ℕ), xs.foldl max acc ≤ acc + xs.sum := by
          intro acc xs
          induction xs generalizing acc with
          | nil => simp
          | cons a xs ih =>
            refine (ih (max acc a)).trans ?_
            simp only [List.sum_cons]
            omega
        simpa using go 0 (l.take i)
      have hle : ∀ x ∈ l.take i, x.size ≤ (encList encNat l).length := fun x hx => by
        have hmem := List.mem_of_mem_take hx
        have h1 := length_le_encList_of_mem encNat hmem
        simpa only [encNat_apply, Nat.size_eq_bits_len] using h1
      have hbd : ∀ x ∈ l.take i, x < 2 ^ (encList encNat l).length := fun x hx =>
        Nat.size_le.mp (hle x hx)
      have hstep : ∀ (acc : ℕ) (xs : List ℕ), acc < 2 ^ (encList encNat l).length →
          (∀ x ∈ xs, x < 2 ^ (encList encNat l).length) →
          xs.foldl max acc < 2 ^ (encList encNat l).length := by
        intro acc xs hacc hxs
        induction xs generalizing acc with
        | nil => exact hacc
        | cons a xs ih =>
          exact ih (max acc a) (max_lt hacc (hxs a List.mem_cons_self))
            fun x hx => hxs x (List.mem_cons_of_mem a hx)
      have hlt := hstep 0 (l.take i) (Nat.two_pow_pos _) hbd
      simp only [id_eq, encNat_apply]
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr hlt)
  exact h

/-- `List.dedup` computed by folding over the reversed list. -/
theorem dedup_eq_foldl_reverse {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (xs : List α) :
    xs.dedup = xs.reverse.foldl (fun acc a => if acc.any (· == a) then acc else a :: acc) [] := by
  rw [List.foldl_reverse]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldr_cons, ← ih]
    by_cases h : a ∈ xs
    · have h' : a ∈ xs.dedup := List.mem_dedup.mpr h
      have hany : xs.dedup.any (· == a) = true := List.any_eq_true.mpr ⟨a, h', beq_self_eq_true a⟩
      rw [List.dedup_cons_of_mem h, hany, ite_eq_left rfl]
    · have h' : a ∉ xs.dedup := fun hm => h (List.mem_dedup.mp hm)
      have hany : xs.dedup.any (· == a) = false := by
        rw [List.any_eq_false]
        intro x hx hbeq
        exact h' ((beq_iff_eq.mp hbeq) ▸ hx)
      rw [List.dedup_cons_of_notMem h, hany]
      simp

/-- Deduplicating a framed list of elements with an injective encoding is polynomial-time. -/
theorem computableInPolyTime_dedup {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (enc : α ↪ List Bool) :
    ComputableInPolyTime (List.dedup : List α → List α) (encList enc) (encList enc) := by
  have hbeq : ComputableInPolyTime (fun p : (List α × α) × α => p.2 == p.1.2)
      (encProd (encProd (encList enc) enc) enc) encBool := by
    have hfun : (fun p : (List α × α) × α => p.2 == p.1.2) =
        fun p => decide (enc p.2 = enc p.1.2) := by
      funext p
      exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, enc.injective.eq_iff])
    rw [hfun]
    exact decide_eq' (encoding_comp (snd _ _)) (encoding_comp (fst _ _).snd')
  have hany : ComputableInPolyTime (fun p : List α × α => p.1.any (· == p.2))
      (encProd (encList enc) enc) encBool :=
    anyWithInput (fst _ _) hbeq
  have hstep : ComputableInPolyTime
      (fun p : List α × α => if p.1.any (· == p.2) then p.1 else p.2 :: p.1)
      (encProd (encList enc) enc) (encList enc) :=
    hany.ite (fst _ _) ((cons enc).comp ((snd (encList enc) enc).prod (fst (encList enc) enc)))
  have hfold := foldl' (encA := enc) (encL := encList enc) (encB := encList enc)
    (list := List.reverse) (init := fun _ => [])
    (step := fun acc a => if acc.any (· == a) then acc else a :: acc)
    (listReverse enc) (const []) hstep
    (B := fun l => (encList enc l).length) .self (fun l i _ => by
      have hlen : ∀ (acc xs : List α),
          (encList enc (xs.foldl (fun acc a => if acc.any (· == a) then acc else a :: acc)
            acc)).length ≤ (encList enc acc).length + (encList enc xs).length := by
        intro acc xs
        induction xs generalizing acc with
        | nil => simp
        | cons a xs ih =>
          refine (ih _).trans ?_
          simp only [Cslib.Encoding.length_encList, List.map_cons,
            List.sum_cons, List.length_cons]
          split
          · omega
          · simp only [List.map_cons, List.sum_cons, List.length_cons]
            omega
      have h1 := hlen [] (l.reverse.take i)
      have h2 : (encList enc (l.reverse.take i)).length ≤ (encList enc l.reverse).length := by
        have hsplit := List.take_append_drop i l.reverse
        have hsum : (encList enc (l.reverse.take i ++ l.reverse.drop i)).length =
            (encList enc (l.reverse.take i)).length + (encList enc (l.reverse.drop i)).length := by
          simp only [Cslib.Encoding.length_encList, List.map_append, List.sum_append,
            List.length_append]
          omega
        rw [hsplit] at hsum
        omega
      have h3 : (encList enc l.reverse).length = (encList enc l).length := by
        simp [Cslib.Encoding.length_encList, List.map_reverse]
      have hnil : (encList enc []).length = 0 := by simp
      omega)
  convert hfold using 1
  funext xs
  exact dedup_eq_foldl_reverse xs

/-! ### Compact register programs -/

/-- One register instruction of a compact local decoder. All computed register values are binary
naturals, capped at `bound = root ^ 10`. -/
inductive CompactReg
  /-- LSB-first value of halo input bits at the given positions. -/
  | word (pos : List ℕ)
  /-- Binary constant (e.g., an initial arc width `W` or `0`). -/
  | const (val : ℕ)
  /-- Sum of earlier registers. -/
  | sum (regs : List ℕ)
  /-- Balanced block size `v / parts + if idx < v % parts then 1 else 0`. -/
  | balanced (reg parts idx : ℕ)
  /-- Grid copy count `listMax regs / denom + 1`. -/
  | gridCopies (regs : List ℕ) (denom : ℕ)
  /-- Grid direction `valReg / (copiesReg * power) + 1`. -/
  | gridDir (valReg copiesReg power : ℕ)
  /-- Linear combination `mulReg * coeff + addReg`. -/
  | linear (mulReg coeff addReg : ℕ)
  /-- Product of two registers. -/
  | mul (a b : ℕ)
  /-- Truncated subtraction of two registers. -/
  | sub (a b : ℕ)
  deriving DecidableEq, Repr

/-- Encoding of a compact register instruction. Only `.const` carries a binary natural (`encNat`);
every register index, halo position, and compressor constant is small (`encUnary`). -/
enc_inductive eCompactReg : CompactReg where
  | word : (encList encUnary)
  | const : encNat
  | sum : (encList encUnary)
  | balanced : encUnary, encUnary, encUnary
  | gridCopies : (encList encUnary), encUnary
  | gridDir : encUnary, encUnary, encUnary
  | linear : encUnary, encUnary, encUnary
  | mul : encUnary, encUnary
  | sub : encUnary, encUnary

attribute [nolint defsWithUnderscore] eCompactReg_toSum eCompactReg_elim

/-- Uncapped value of a compact register instruction. -/
def CompactReg.evalRaw (input : List Bool) (regs : List ℕ) : CompactReg → ℕ
  | .word pos => BitString.lsbValue (pos.map (input.getD · false))
  | .const val => val
  | .sum rs => (rs.map (regs.getD · 0)).sum
  | .balanced r parts idx =>
    let v := regs.getD r 0
    v / parts + if idx < v % parts then 1 else 0
  | .gridCopies rs denom => listMax (rs.map (regs.getD · 0)) / denom + 1
  | .gridDir valReg copiesReg power =>
    regs.getD valReg 0 / (regs.getD copiesReg 0 * power) + 1
  | .linear mulReg coeff addReg =>
    regs.getD mulReg 0 * coeff + regs.getD addReg 0
  | .mul a b => regs.getD a 0 * regs.getD b 0
  | .sub a b => regs.getD a 0 - regs.getD b 0

/-- Run a compact register program, capping every register value by `bound` so register widths stay
logarithmic in `bound` even on adversarial inputs. -/
def runCompactRegs (bound : ℕ) (input : List Bool) (prog : List CompactReg) : List ℕ :=
  prog.foldl (fun rs g => rs ++ [min bound (g.evalRaw input rs)]) []

@[simp] theorem runCompactRegs_nil (bound : ℕ) (input : List Bool) :
    runCompactRegs bound input [] = [] := rfl

theorem runCompactRegs_concat (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    (g : CompactReg) :
    runCompactRegs bound input (prog ++ [g]) =
      runCompactRegs bound input prog ++
        [min bound (g.evalRaw input (runCompactRegs bound input prog))] := by
  simp [runCompactRegs, List.foldl_append]

@[simp] theorem length_runCompactRegs (bound : ℕ) (input : List Bool) (prog : List CompactReg) :
    (runCompactRegs bound input prog).length = prog.length := by
  induction prog using List.reverseRecOn with
  | nil => rfl
  | append_singleton prog g ih => simp [runCompactRegs_concat, ih]

theorem runCompactRegs_mem_le (bound : ℕ) (input : List Bool) (prog : List CompactReg) :
    ∀ v ∈ runCompactRegs bound input prog, v ≤ bound := by
  induction prog using List.reverseRecOn with
  | nil => simp
  | append_singleton prog g ih =>
    rw [runCompactRegs_concat]
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ih v hv
    · simp only [List.mem_singleton] at hv
      subst hv
      exact min_le_left ..

theorem runCompactRegs_take (bound : ℕ) (input : List Bool) (prog : List CompactReg) (i : ℕ) :
    runCompactRegs bound input (prog.take i) = (runCompactRegs bound input prog).take i := by
  induction prog using List.reverseRecOn with
  | nil => simp
  | append_singleton prog g ih =>
    rw [runCompactRegs_concat]
    rcases Nat.lt_or_ge i (prog.length + 1) with hi | hi
    · rcases Nat.lt_or_ge i prog.length with hi' | hi'
      · rw [List.take_append_of_le_length hi'.le, ih,
          List.take_append_of_le_length (by simpa using hi'.le)]
      · have hi'' : i = prog.length := by omega
        subst hi''
        rw [List.take_append_of_le_length le_rfl, List.take_length,
          List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    · rw [List.take_of_length_le (by simpa using hi), List.take_of_length_le (by simpa using hi),
        runCompactRegs_concat]

theorem getD_runCompactRegs_take (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    {k i : ℕ} (h : k < i) :
    (runCompactRegs bound input (prog.take i)).getD k 0 =
      (runCompactRegs bound input prog).getD k 0 := by
  rw [runCompactRegs_take, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt h]

theorem getD_runCompactRegs (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    {i : ℕ} (h : i < prog.length) :
    (runCompactRegs bound input prog).getD i 0 =
      min bound (prog[i].evalRaw input (runCompactRegs bound input (prog.take i))) := by
  have hsplit : prog.take (i + 1) = prog.take i ++ [prog[i]] :=
    List.take_succ_eq_append_getElem h
  have hlen : (runCompactRegs bound input (prog.take i)).length = i := by simp; omega
  rw [← getD_runCompactRegs_take bound input prog (Nat.lt_succ_self i), hsplit,
    runCompactRegs_concat]
  simp [List.getD_eq_getElem?_getD, hlen]

/-- Evaluating a single compact register instruction is polynomial-time. -/
theorem computableInPolyTime_compactReg_evalRaw :
    ComputableInPolyTime
      (fun p : (List Bool × List ℕ) × CompactReg => p.2.evalRaw p.1.1 p.1.2)
      (encProd (encProd encBits (encList encNat)) eCompactReg) encNat := by
  let encP := encProd encBits (encList encNat)
  have hread {γ : Type} {encIn : γ ↪ List Bool}
      {regs : γ → List ℕ} {idx : γ → ℕ}
      (hregs : ComputableInPolyTime regs encIn (encList encNat))
      (hidx : ComputableInPolyTime idx encIn encUnary) :
      ComputableInPolyTime (fun x => (regs x).getD (idx x) 0) encIn encNat :=
    listGetDWithInput hregs hidx 0
  have hmapRegs {γ : Type} {encIn : γ ↪ List Bool}
      {regs : γ → List ℕ} {rs : γ → List ℕ}
      (hregs : ComputableInPolyTime regs encIn (encList encNat))
      (hrs : ComputableInPolyTime rs encIn (encList encUnary)) :
      ComputableInPolyTime (fun x => (rs x).map ((regs x).getD · 0)) encIn (encList encNat) :=
    mapWithInput hrs (hread (hregs.comp (fst encIn encUnary)) (snd encIn encUnary))
  have g0 : ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × List ℕ =>
        BitString.lsbValue (q.2.map (q.1.1.getD · false)))
      (encProd encP (encList encUnary)) encNat := by
    refine lsbValue_polyTime ((bits_encList_polyTime encBool).2.comp ?_)
    exact mapWithInput (snd encP (encList encUnary)) (by fun_prop)
  have g1 : ComputableInPolyTime (fun q : (List Bool × List ℕ) × ℕ => q.2)
      (encProd encP encNat) encNat := snd encP encNat
  have g2 : ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × List ℕ => (q.2.map (q.1.2.getD · 0)).sum)
      (encProd encP (encList encUnary)) encNat :=
    binary_sum.comp (hmapRegs (fst encP _).snd' (snd encP _))
  have g3 : ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × (ℕ × ℕ × ℕ) =>
        let v := q.1.2.getD q.2.1 0
        v / q.2.2.1 + if q.2.2.2 < v % q.2.2.1 then 1 else 0)
      (encProd encP (encProd encUnary (encProd encUnary encUnary))) encNat := by
    let encA := encProd encUnary (encProd encUnary encUnary)
    have hv := hread (fst encP encA).snd' (snd encP encA).fst'
    have hparts := unary_to_binary.comp (snd encP encA).snd'.fst'
    have hidx := unary_to_binary.comp (snd encP encA).snd'.snd'
    have hq := binary_div' hv hparts
    have hr := binary_mod' hv hparts
    have hcond := binary_lt' hidx hr
    convert binary_add' hq (hcond.ite (const 1) (const 0)) using 1
    funext q
    simp
  have g4 : ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × (List ℕ × ℕ) =>
        listMax (q.2.1.map (q.1.2.getD · 0)) / q.2.2 + 1)
      (encProd encP (encProd (encList encUnary) encUnary)) encNat := by
    let encA := encProd (encList encUnary) encUnary
    have hmax := computableInPolyTime_listMax.comp
      (hmapRegs (fst encP encA).snd' (snd encP encA).fst')
    have hden := unary_to_binary.comp (snd encP encA).snd'
    exact binary_add' (binary_div' hmax hden) (const 1)
  have g5 : ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × (ℕ × ℕ × ℕ) =>
        q.1.2.getD q.2.1 0 / (q.1.2.getD q.2.2.1 0 * q.2.2.2) + 1)
      (encProd encP (encProd encUnary (encProd encUnary encUnary))) encNat := by
    let encA := encProd encUnary (encProd encUnary encUnary)
    have hval := hread (fst encP encA).snd' (snd encP encA).fst'
    have hcop := hread (fst encP encA).snd' (snd encP encA).snd'.fst'
    have hpow := unary_to_binary.comp (snd encP encA).snd'.snd'
    exact binary_add' (binary_div' hval (binary_mul' hcop hpow)) (const 1)
  have g6 : ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × (ℕ × ℕ × ℕ) =>
        q.1.2.getD q.2.1 0 * q.2.2.1 + q.1.2.getD q.2.2.2 0)
      (encProd encP (encProd encUnary (encProd encUnary encUnary))) encNat := by
    let encA := encProd encUnary (encProd encUnary encUnary)
    have hm := hread (fst encP encA).snd' (snd encP encA).fst'
    have hc := unary_to_binary.comp (snd encP encA).snd'.fst'
    have ha := hread (fst encP encA).snd' (snd encP encA).snd'.snd'
    exact binary_add' (binary_mul' hm hc) ha
  have g7 : ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × (ℕ × ℕ) => q.1.2.getD q.2.1 0 * q.1.2.getD q.2.2 0)
      (encProd encP (encProd encUnary encUnary)) encNat := by
    let encA := encProd encUnary encUnary
    exact binary_mul' (hread (fst encP encA).snd' (snd encP encA).fst')
      (hread (fst encP encA).snd' (snd encP encA).snd')
  have g8 : ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × (ℕ × ℕ) => q.1.2.getD q.2.1 0 - q.1.2.getD q.2.2 0)
      (encProd encP (encProd encUnary encUnary)) encNat := by
    let encA := encProd encUnary encUnary
    exact binary_sub' (hread (fst encP encA).snd' (snd encP encA).fst')
      (hread (fst encP encA).snd' (snd encP encA).snd')
  have h := eCompactReg_elim_polyTime (encP := encP) (encE := encNat)
    g0 g1 g2 g3 g4 g5 g6 g7 g8
  convert h using 1
  funext ⟨⟨inp, regs⟩, g⟩
  cases g <;> rfl

/-- Running a compact register program with unary cap `bound` is polynomial-time. -/
theorem computableInPolyTime_runCompactRegs :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List CompactReg => runCompactRegs p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) (encList eCompactReg)) (encList encNat) := by
  let encIn := encProd (encProd encUnary encBits) (encList eCompactReg)
  let encPar := encProd encUnary encBits
  let encStep := encProd (encProd encPar (encList encNat)) eCompactReg
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List ℕ) × CompactReg =>
        q.1.2 ++ [min q.1.1.1 (q.2.evalRaw q.1.1.2 q.1.2)])
      encStep (encList encNat) := by
    have hpar := (fst (encProd encPar (encList encNat)) eCompactReg).fst'
    have hregs := (fst (encProd encPar (encList encNat)) eCompactReg).snd'
    have hg := snd (encProd encPar (encList encNat)) eCompactReg
    have heval := computableInPolyTime_compactReg_evalRaw.comp ((hpar.snd'.prod hregs).prod hg)
    have hcap := binary_min' (unary_to_binary.comp hpar.fst') heval
    exact (listAppend encNat).comp (hregs.prod ((cons encNat).comp (hcap.prod (const []))))
  have hfold := foldlWith_of_bounded_growth (encA := eCompactReg) (encL := encList eCompactReg)
    (encP := encPar) (encB := encList encNat)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ => [])
    (step := fun p rs g => rs ++ [min p.1 (g.evalRaw p.2 rs)])
    (fst encPar (encList eCompactReg)) (snd encPar (encList eCompactReg)) (const []) hstep
    (growth := fun p => 2 * p.1.1 + 3)
    (((PolyBounded.const 2).mul ((fst encPar _).fst'.polyBounded_length.mono fun p => by
        simp [encUnary_apply])).add (.const 3))
    (fun p rs g _ => by
      have hmin : min p.1.1 (g.evalRaw p.1.2 rs) ≤ p.1.1 := min_le_left ..
      have hsize : (min p.1.1 (g.evalRaw p.1.2 rs)).size ≤ p.1.1 :=
        (Nat.size_le_self _).trans hmin
      simp only [Cslib.Encoding.length_encList, List.map_append, List.sum_append,
        List.length_append, List.map_singleton, List.sum_singleton, List.length_singleton,
        encNat_apply]
      rw [Nat.size_eq_bits_len]
      omega)
  exact hfold

/-! ### Fixed compressor catalog and compact stage specifications -/

/-- Fixed `O_T(1)` catalog entry for a shrinking map at `(party, dir_ab, dir_cd)`. -/
structure ShrinkCatalogEntry where
  headerBits : ℕ
  selectors : ℕ
  widths : List (List ℕ)
  checkWidths : List (List ℕ)
  chunk : ℕ
  table : List (List ℕ)
  deriving DecidableEq, Repr

/-- Default blank shrinking catalog entry. -/
def ShrinkCatalogEntry.blank : ShrinkCatalogEntry := ⟨0, 0, [], [], 0, []⟩

enc_structure eShrinkCatalogEntry : ShrinkCatalogEntry where
  headerBits : encUnary, selectors : encUnary, widths : (encList (encList encUnary)),
  checkWidths : (encList (encList encUnary)), chunk : encUnary,
  table : (encList (encList encUnary))

/-- Fixed `O_T(1)` catalog entry for a refresh port map at `(port, dir)`. -/
structure RefreshCatalogEntry where
  headerBits : ℕ
  selectors : ℕ
  widths : List (List ℕ)
  baseWidths : List ℕ
  checkWidths : List (List ℕ)
  table : List (List ℕ)
  deriving DecidableEq, Repr

/-- Default blank refresh catalog entry. -/
def RefreshCatalogEntry.blank : RefreshCatalogEntry := ⟨0, 0, [], [], [], []⟩

enc_structure eRefreshCatalogEntry : RefreshCatalogEntry where
  headerBits : encUnary, selectors : encUnary, widths : (encList (encList encUnary)),
  baseWidths : (encList encUnary), checkWidths : (encList (encList encUnary)),
  table : (encList (encList encUnary))

/-- The fixed `O_T(1)` catalog of a compressor `T`, baked into the verifier machine (not shipped
in local jobs). -/
structure CompactCatalog where
  shrink : List (List ℕ × ShrinkCatalogEntry)
  refresh : List (List ℕ × RefreshCatalogEntry)
  deriving DecidableEq, Repr

/-- A piece whose offsets and widths are read from registers. -/
inductive CompactPiece
  | hid (startReg widthReg : ℕ)
  | recv (startReg widthReg : ℕ)
  | zero (widthReg : ℕ)
  | slice (fields : List ℕ) (startReg widthReg : ℕ)
  deriving DecidableEq, Repr

enc_inductive eCompactPiece : CompactPiece where
  | hid : encUnary, encUnary
  | recv : encUnary, encUnary
  | zero : encUnary
  | slice : (encList encUnary), encUnary, encUnary

attribute [nolint defsWithUnderscore] eCompactPiece_toSum eCompactPiece_elim

/-- Compact specification of a shrinking map: only structural indices and register indices. -/
structure CompactMapSpec where
  partyIdx : ℕ
  copiesReg : ℕ
  dirRegs : List ℕ
  anchor : ℕ
  supply : List ℕ
  checkRegs : List ℕ
  demand : ℕ
  deriving DecidableEq, Repr

enc_structure eCompactMapSpec : CompactMapSpec where
  partyIdx : encUnary, copiesReg : encUnary, dirRegs : (encList encUnary), anchor : encUnary,
  supply : (encList encUnary), checkRegs : (encList encUnary), demand : encUnary

/-- Compact specification of a shrinking stage leaf. -/
structure CompactStageSpec where
  hiddenReg : ℕ
  fieldSpecs : List (List CompactPiece)
  maps : List CompactMapSpec
  oldOut : List (List CompactPiece)
  deriving DecidableEq, Repr

enc_structure eCompactStageSpec : CompactStageSpec where
  hiddenReg : encUnary, fieldSpecs : (encList (encList eCompactPiece)),
  maps : (encList eCompactMapSpec), oldOut : (encList (encList eCompactPiece))

/-- Compact specification of a refresh map: only structural indices and register indices. -/
structure CompactCopyMapSpec where
  portIdx : ℕ
  copiesReg : ℕ
  dirRegs : List ℕ
  anchor : ℕ
  supply : List ℕ
  payloadRegs : List ℕ
  tieFields : List ℕ
  tieWidthRegs : List ℕ
  deriving DecidableEq, Repr

enc_structure eCompactCopyMapSpec : CompactCopyMapSpec where
  portIdx : encUnary, copiesReg : encUnary, dirRegs : (encList encUnary), anchor : encUnary,
  supply : (encList encUnary), payloadRegs : (encList encUnary), tieFields : (encList encUnary),
  tieWidthRegs : (encList encUnary)

/-- Compact specification of a refresh stage leaf. -/
structure CompactCopyStageSpec where
  hiddenReg : ℕ
  fieldSpecs : List (List CompactPiece)
  maps : List CompactCopyMapSpec
  oldOut : List (List CompactPiece)
  deriving DecidableEq, Repr

enc_structure eCompactCopyStageSpec : CompactCopyStageSpec where
  hiddenReg : encUnary, fieldSpecs : (encList (encList eCompactPiece)),
  maps : (encList eCompactCopyMapSpec), oldOut : (encList (encList eCompactPiece))

/-- Compact postfix recipe operations without `realizedDedup` tables. -/
inductive CompactOp
  | shrink (spec : CompactStageSpec)
  | refresh (spec : CompactCopyStageSpec)
  | identity (fields widthReg : ℕ)
  | rekey (route : List (Option ℕ))
  | append (lower : ℕ) (route : LocalRecipe.Route)
  deriving DecidableEq, Repr

enc_inductive eCompactOp : CompactOp where
  | shrink : eCompactStageSpec
  | refresh : eCompactCopyStageSpec
  | identity : encUnary, encUnary
  | rekey : (encList (encOption encUnary))
  | append : encUnary, eRoute

attribute [nolint defsWithUnderscore] eCompactOp_toSum eCompactOp_elim

/-- A compact decoder head for a single `(base, layoutBits)` pair: a compact binary register
program and a compact postfix recipe program. -/
abbrev CompactHead := List CompactReg × List CompactOp

/-- Encoding of a compact head. -/
abbrev eCompactHead : CompactHead ↪ List Bool :=
  encProd (encList eCompactReg) (encList eCompactOp)

/-! ### Materialization to `TOp` and decoding -/

/-- Read register `r` capped by `bound`. -/
def regVal (bound : ℕ) (regs : List ℕ) (r : ℕ) : ℕ :=
  min bound (regs.getD r 0)

/-- Materialize a compact piece into a `Recipe.Piece`. -/
def CompactPiece.materialize (bound : ℕ) (regs : List ℕ) : CompactPiece → Piece
  | .hid s w => .hid (regVal bound regs s) (regVal bound regs w)
  | .recv s w => .recv (regVal bound regs s) (regVal bound regs w)
  | .zero w => .zero (regVal bound regs w)
  | .slice fs s w => .slice fs (regVal bound regs s) (regVal bound regs w)

/-- Materialize a compact shrinking map spec using the fixed catalog. -/
def CompactMapSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (m : CompactMapSpec) : MapSpec :=
  let key := m.partyIdx :: m.dirRegs.map (regs.getD · 0)
  let entry := (cat.shrink.lookup key).getD .blank
  { copies := regVal bound regs m.copiesReg
    headerBits := entry.headerBits
    selectors := entry.selectors
    anchor := m.anchor
    supply := m.supply
    widths := entry.widths
    checks := (List.range entry.checkWidths.length).map fun i =>
      (entry.checkWidths.getD i [], regVal bound regs (m.checkRegs.getD i 0))
    demand := m.demand
    chunk := entry.chunk
    table := entry.table }

/-- Materialize a compact shrinking stage leaf into `StageData`. -/
def CompactStageSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (s : CompactStageSpec) : StageData where
  hidden := regVal bound regs s.hiddenReg
  fields := s.fieldSpecs.map (List.map (CompactPiece.materialize bound regs))
  maps := s.maps.map (CompactMapSpec.materialize cat bound regs)
  oldOut := s.oldOut.map (List.map (CompactPiece.materialize bound regs))

/-- The demand pieces for copy `i` of a compact refresh map. -/
def CompactCopyMapSpec.demandCopy (bound : ℕ) (regs : List ℕ) (baseWidths : List ℕ)
    (m : CompactCopyMapSpec) (i : ℕ) : List Piece :=
  ((List.range m.tieFields.length).map fun q =>
    let b := baseWidths.getD q 0
    let f := m.tieFields.getD q 0
    let tw := regVal bound regs (m.tieWidthRegs.getD q 0)
    [.slice [f] (i * b) b, .zero (b - (tw - i * b))]).flatten

/-- Materialize a compact refresh map spec using the fixed catalog. -/
def CompactCopyMapSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (m : CompactCopyMapSpec) : CopyMapSpec :=
  let key := m.portIdx :: m.dirRegs.map (regs.getD · 0)
  let entry := (cat.refresh.lookup key).getD .blank
  let copies := regVal bound regs m.copiesReg
  { copies := copies
    headerBits := entry.headerBits
    selectors := entry.selectors
    anchor := m.anchor
    supply := m.supply
    widths := entry.widths
    checks := ((List.range entry.checkWidths.length).map fun i =>
      (entry.checkWidths.getD i [], regVal bound regs (m.payloadRegs.getD i 0))).dedup
    demand := (List.range copies).map (m.demandCopy bound regs entry.baseWidths)
    table := entry.table }

/-- Materialize a compact refresh stage leaf into `CopyStageData`. -/
def CompactCopyStageSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (s : CompactCopyStageSpec) : CopyStageData where
  hidden := regVal bound regs s.hiddenReg
  fields := s.fieldSpecs.map (List.map (CompactPiece.materialize bound regs))
  maps := s.maps.map (CompactCopyMapSpec.materialize cat bound regs)
  oldOut := s.oldOut.map (List.map (CompactPiece.materialize bound regs))

/-- Materialize a compact postfix operation into a singleton `Recipe.TOp`. -/
def CompactOp.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ) : CompactOp → TOp
  | .shrink s => .shrink [] [([], s.materialize cat bound regs)]
  | .refresh s => .refresh [] [([], s.materialize cat bound regs)]
  | .identity f r => .identity f [] [([], regVal bound regs r)]
  | .rekey route => .rekey route
  | .append lower route => .append lower route

/-- **Compact local decoder**: evaluate the compact register program with cap `root ^ 10`,
materialize every leaf into a singleton `TOp`, and execute `evalOps`. -/
def decodeCompactRecipe (cat : CompactCatalog) (root : ℕ) (head : CompactHead)
    (halo : List Bool) : LocalRecipe :=
  let bound := root ^ 10
  let regs := runCompactRegs bound halo head.1
  evalOps [] (head.2.map (CompactOp.materialize cat bound regs))

/-! ### Exact agreement with `LocalData.recipe` -/

theorem CompactOp.materialize_shrink_yields (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (s : CompactStageSpec) :
    (CompactOp.shrink s).materialize cat bound regs |>.Yields []
      (s.materialize cat bound regs).recipe :=
  TOp.yields_shrink (by simp [keyOfRegs])

theorem CompactOp.materialize_refresh_yields (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (s : CompactCopyStageSpec) :
    (CompactOp.refresh s).materialize cat bound regs |>.Yields []
      (s.materialize cat bound regs).recipe :=
  TOp.yields_refresh (by simp [keyOfRegs])

theorem CompactOp.materialize_identity_yields (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (f r : ℕ) :
    (CompactOp.identity f r).materialize cat bound regs |>.Yields []
      (LocalRecipe.identity f (regVal bound regs r)) :=
  TOp.yields_identity (by simp [keyOfRegs])

/-- **Semantic bridge to `LocalData.recipe`**: whenever a compact postfix program is obtained from
`LocalData.flattenWith` by replacing leaves with compact ops whose materialization yields each
leaf's recipe, `decodeCompactRecipe` produces the exact recipe of `data`. -/
theorem decodeCompactRecipe_eq_of_picks (cat : CompactCatalog) (root : ℕ) (head : CompactHead)
    (halo : List Bool) (data : LocalData) (leaf : List ℕ → TOp)
    (hflat : head.2.map (CompactOp.materialize cat (root ^ 10)
      (runCompactRegs (root ^ 10) halo head.1)) = data.flattenWith leaf)
    (hpicks : data.Picks [] leaf) :
    decodeCompactRecipe cat root head halo = data.recipe := by
  unfold decodeCompactRecipe
  dsimp only
  rw [hflat]
  exact evalOps_flattenWith hpicks

/-! ### Polynomial-time certificates for materialization and decoding -/

section MaterializePolyTime

private theorem regVal_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {bound : γ → ℕ} {regs : γ → List ℕ} {r : γ → ℕ}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => regVal (bound x) (regs x) (r x)) encIn encUnary :=
  binary_min_unary' hb (listGetDWithInput hregs hr 0)

theorem computableInPolyTime_compactPiece_materialize :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactPiece => p.2.materialize p.1.1 p.1.2)
      (encProd (encProd encUnary (encList encNat)) eCompactPiece) ePiece := by
  let encP := encProd encUnary (encList encNat)
  have g0 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (ℕ × ℕ) =>
        Piece.hid (regVal q.1.1 q.1.2 q.2.1) (regVal q.1.1 q.1.2 q.2.2))
      (encProd encP (encProd encUnary encUnary)) ePiece := by
    let encA := encProd encUnary encUnary
    exact ePiece_hid_polyTime
      (regVal_polyTime (fst encP encA).fst' (fst encP encA).snd' (snd encP encA).fst')
      (regVal_polyTime (fst encP encA).fst' (fst encP encA).snd' (snd encP encA).snd')
  have g1 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (ℕ × ℕ) =>
        Piece.recv (regVal q.1.1 q.1.2 q.2.1) (regVal q.1.1 q.1.2 q.2.2))
      (encProd encP (encProd encUnary encUnary)) ePiece := by
    let encA := encProd encUnary encUnary
    exact ePiece_recv_polyTime
      (regVal_polyTime (fst encP encA).fst' (fst encP encA).snd' (snd encP encA).fst')
      (regVal_polyTime (fst encP encA).fst' (fst encP encA).snd' (snd encP encA).snd')
  have g2 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ => Piece.zero (regVal q.1.1 q.1.2 q.2))
      (encProd encP encUnary) ePiece :=
    ePiece_zero_polyTime
      (regVal_polyTime (fst encP encUnary).fst' (fst encP encUnary).snd' (snd encP encUnary))
  have g3 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (List ℕ × ℕ × ℕ) =>
        Piece.slice q.2.1 (regVal q.1.1 q.1.2 q.2.2.1) (regVal q.1.1 q.1.2 q.2.2.2))
      (encProd encP (encProd (encList encUnary) (encProd encUnary encUnary))) ePiece := by
    let encA := encProd (encList encUnary) (encProd encUnary encUnary)
    exact ePiece_slice_polyTime (snd encP encA).fst'
      (regVal_polyTime (fst encP encA).fst' (fst encP encA).snd' (snd encP encA).snd'.fst')
      (regVal_polyTime (fst encP encA).fst' (fst encP encA).snd' (snd encP encA).snd'.snd')
  have h := eCompactPiece_elim_polyTime (encP := encP) (encE := ePiece) g0 g1 g2 g3
  convert h using 1
  funext ⟨⟨b, rs⟩, pc⟩
  cases pc <;> rfl

private theorem materializePieces_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {bound : γ → ℕ} {regs : γ → List ℕ} {ps : γ → List (List CompactPiece)}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hps : ComputableInPolyTime ps encIn (encList (encList eCompactPiece))) :
    ComputableInPolyTime
      (fun x => (ps x).map (List.map (CompactPiece.materialize (bound x) (regs x))))
      encIn eFieldPieces := by
  let enc1 := encProd encIn (encList eCompactPiece)
  refine mapWithInput hps ?_
  refine mapWithInput (snd encIn (encList eCompactPiece)) ?_
  have hb' := hb.comp ((fst encIn (encList eCompactPiece)).comp (fst enc1 eCompactPiece))
  have hr' := hregs.comp ((fst encIn (encList eCompactPiece)).comp (fst enc1 eCompactPiece))
  exact computableInPolyTime_compactPiece_materialize.comp
    ((hb'.prod hr').prod (snd enc1 eCompactPiece))

private theorem catalogLookup_polyTime {γ α : Type} {encIn : γ ↪ List Bool}
    (encEntry : α ↪ List Bool) (table : List (List ℕ × α)) (blank : α)
    {regs dirs : γ → List ℕ} {idx : γ → ℕ}
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hdirs : ComputableInPolyTime dirs encIn (encList encUnary)) :
    ComputableInPolyTime (fun x =>
      (table.lookup (idx x :: (dirs x).map ((regs x).getD · 0))).getD blank) encIn encEntry := by
  have values : ComputableInPolyTime (fun x => (dirs x).map ((regs x).getD · 0))
      encIn (encList encNat) :=
    mapWithInput hdirs
      (listGetDWithInput (hregs.comp (fst encIn encUnary)) (snd encIn encUnary) 0)
  have key := (cons encNat).comp ((unary_to_binary.comp hidx).prod values)
  exact optionGetDWithInput
    ((listLookup (encList encNat) encEntry).comp (key.prod (const table))) (const blank)

private theorem materializeChecks_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {bound : γ → ℕ} {regs ids : γ → List ℕ} {widths : γ → List (List ℕ)}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hcw : ComputableInPolyTime widths encIn (encList (encList encUnary)))
    (hids : ComputableInPolyTime ids encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => (List.range (widths x).length).map fun i =>
      ((widths x).getD i [], regVal (bound x) (regs x) ((ids x).getD i 0)))
      encIn (encList (encProd (encList encUnary) encUnary)) := by
  refine mapWithInput (range.comp ((length (encList encUnary)).comp hcw)) ?_
  have hi := snd encIn encUnary
  have hwidth := listGetDWithInput (hcw.comp (fst encIn encUnary)) hi []
  have hreg := listGetDWithInput (hids.comp (fst encIn encUnary)) hi 0
  exact hwidth.prod (regVal_polyTime (hb.comp (fst encIn encUnary))
    (hregs.comp (fst encIn encUnary)) hreg)

theorem computableInPolyTime_compactMapSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactMapSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd (encProd encUnary (encList encNat)) eCompactMapSpec) eMapSpec := by
  let encP := encProd encUnary (encList encNat)
  have hb := (fst encP eCompactMapSpec).fst'
  have hregs := (fst encP eCompactMapSpec).snd'
  have hm := snd encP eCompactMapSpec
  have hentry := catalogLookup_polyTime eShrinkCatalogEntry cat.shrink .blank hregs
    (eCompactMapSpec_partyIdx_polyTime hm) (eCompactMapSpec_dirRegs_polyTime hm)
  have hchecks := materializeChecks_polyTime hb hregs
    (eShrinkCatalogEntry_checkWidths_polyTime hentry) (eCompactMapSpec_checkRegs_polyTime hm)
  exact eMapSpec_mk_polyTime
    (regVal_polyTime hb hregs (eCompactMapSpec_copiesReg_polyTime hm))
    (eShrinkCatalogEntry_headerBits_polyTime hentry)
    (eShrinkCatalogEntry_selectors_polyTime hentry)
    (eCompactMapSpec_anchor_polyTime hm)
    (eCompactMapSpec_supply_polyTime hm)
    (eShrinkCatalogEntry_widths_polyTime hentry)
    hchecks
    (eCompactMapSpec_demand_polyTime hm)
    (eShrinkCatalogEntry_chunk_polyTime hentry)
    (eShrinkCatalogEntry_table_polyTime hentry)

theorem computableInPolyTime_compactStageSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactStageSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd (encProd encUnary (encList encNat)) eCompactStageSpec) eStageData := by
  let encP := encProd encUnary (encList encNat)
  let enc := encProd encP eCompactStageSpec
  have hb := (fst encP eCompactStageSpec).fst'
  have hregs := (fst encP eCompactStageSpec).snd'
  have hs := snd encP eCompactStageSpec
  have hhid := regVal_polyTime hb hregs (eCompactStageSpec_hiddenReg_polyTime hs)
  have hfields := materializePieces_polyTime hb hregs (eCompactStageSpec_fieldSpecs_polyTime hs)
  have hmaps : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactStageSpec =>
        p.2.maps.map (CompactMapSpec.materialize cat p.1.1 p.1.2))
      enc (encList eMapSpec) :=
    mapWithInput (eCompactStageSpec_maps_polyTime hs)
      ((computableInPolyTime_compactMapSpec_materialize cat).comp
        (((hb.comp (fst enc eCompactMapSpec)).prod (hregs.comp (fst enc eCompactMapSpec))).prod
          (snd enc eCompactMapSpec)))
  have hold := materializePieces_polyTime hb hregs (eCompactStageSpec_oldOut_polyTime hs)
  exact (hhid.prod (hfields.prod (hmaps.prod hold))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_compactCopyMapSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactCopyMapSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd (encProd encUnary (encList encNat)) eCompactCopyMapSpec) eCopyMapSpec := by
  let encP := encProd encUnary (encList encNat)
  let enc := encProd encP eCompactCopyMapSpec
  have hb := (fst encP eCompactCopyMapSpec).fst'
  have hregs := (fst encP eCompactCopyMapSpec).snd'
  have hm := snd encP eCompactCopyMapSpec
  have hentry := catalogLookup_polyTime eRefreshCatalogEntry cat.refresh .blank hregs
    (eCompactCopyMapSpec_portIdx_polyTime hm) (eCompactCopyMapSpec_dirRegs_polyTime hm)
  have hcopies := regVal_polyTime hb hregs (eCompactCopyMapSpec_copiesReg_polyTime hm)
  have hchecksRaw := materializeChecks_polyTime hb hregs
    (eRefreshCatalogEntry_checkWidths_polyTime hentry) (eCompactCopyMapSpec_payloadRegs_polyTime hm)
  have hchecks := (computableInPolyTime_dedup (encProd (encList encUnary) encUnary)).comp hchecksRaw
  have hdemand : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactCopyMapSpec =>
        let entry :=
          (cat.refresh.lookup (p.2.portIdx :: p.2.dirRegs.map (p.1.2.getD · 0))).getD .blank
        (List.range (regVal p.1.1 p.1.2 p.2.copiesReg)).map
          (p.2.demandCopy p.1.1 p.1.2 entry.baseWidths))
      enc eFieldPieces := by
    refine mapWithInput (range.comp hcopies) ?_
    unfold CompactCopyMapSpec.demandCopy
    have htf := (eCompactCopyMapSpec_tieFields_polyTime hm).comp (fst enc encUnary)
    have htwr := (eCompactCopyMapSpec_tieWidthRegs_polyTime hm).comp (fst enc encUnary)
    have hbw := (eRefreshCatalogEntry_baseWidths_polyTime hentry).comp (fst enc encUnary)
    refine flatMapWithInput (range.comp ((length encUnary).comp htf)) ?_
    have hp := fst (encProd enc encUnary) encUnary
    have hi := hp.snd'
    have hq := snd (encProd enc encUnary) encUnary
    have hbVal := listGetDWithInput (hbw.comp hp) hq 0
    have hfVal := listGetDWithInput (htf.comp hp) hq 0
    have htwIdx := listGetDWithInput (htwr.comp hp) hq 0
    have htwVal := regVal_polyTime (hb.comp hp.fst') (hregs.comp hp.fst') htwIdx
    have hprod := unary_mul' hi hbVal
    have hslice := ePiece_slice_polyTime
      ((cons encUnary).comp (hfVal.prod (const []))) hprod hbVal
    have hzero := ePiece_zero_polyTime (unary_sub' hbVal (unary_sub' htwVal hprod))
    exact (cons ePiece).comp (hslice.prod ((cons ePiece).comp (hzero.prod (const []))))
  exact eCopyMapSpec_mk_polyTime
    hcopies
    (eRefreshCatalogEntry_headerBits_polyTime hentry)
    (eRefreshCatalogEntry_selectors_polyTime hentry)
    (eCompactCopyMapSpec_anchor_polyTime hm)
    (eCompactCopyMapSpec_supply_polyTime hm)
    (eRefreshCatalogEntry_widths_polyTime hentry)
    hchecks
    hdemand
    (eRefreshCatalogEntry_table_polyTime hentry)

theorem computableInPolyTime_compactCopyStageSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactCopyStageSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd (encProd encUnary (encList encNat)) eCompactCopyStageSpec) eCopyStageData := by
  let encP := encProd encUnary (encList encNat)
  let enc := encProd encP eCompactCopyStageSpec
  have hb := (fst encP eCompactCopyStageSpec).fst'
  have hregs := (fst encP eCompactCopyStageSpec).snd'
  have hs := snd encP eCompactCopyStageSpec
  have hhid := regVal_polyTime hb hregs (eCompactCopyStageSpec_hiddenReg_polyTime hs)
  have hfields := materializePieces_polyTime hb hregs (eCompactCopyStageSpec_fieldSpecs_polyTime hs)
  have hmaps : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactCopyStageSpec =>
        p.2.maps.map (CompactCopyMapSpec.materialize cat p.1.1 p.1.2))
      enc (encList eCopyMapSpec) :=
    mapWithInput (eCompactCopyStageSpec_maps_polyTime hs)
      ((computableInPolyTime_compactCopyMapSpec_materialize cat).comp
        (((hb.comp (fst enc eCompactCopyMapSpec)).prod
          (hregs.comp (fst enc eCompactCopyMapSpec))).prod (snd enc eCompactCopyMapSpec)))
  have hold := materializePieces_polyTime hb hregs (eCompactCopyStageSpec_oldOut_polyTime hs)
  exact (hhid.prod (hfields.prod (hmaps.prod hold))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_compactOp_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactOp => p.2.materialize cat p.1.1 p.1.2)
      (encProd (encProd encUnary (encList encNat)) eCompactOp) eTOp := by
  let encP := encProd encUnary (encList encNat)
  have g0 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × CompactStageSpec =>
        TOp.shrink [] [([], q.2.materialize cat q.1.1 q.1.2)])
      (encProd encP eCompactStageSpec) eTOp :=
    eTOp_shrink_polyTime (const [])
      ((cons (encProd (encList encNat) eStageData)).comp
        (((const []).prod (computableInPolyTime_compactStageSpec_materialize cat)).prod (const [])))
  have g1 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × CompactCopyStageSpec =>
        TOp.refresh [] [([], q.2.materialize cat q.1.1 q.1.2)])
      (encProd encP eCompactCopyStageSpec) eTOp :=
    eTOp_refresh_polyTime (const [])
      ((cons (encProd (encList encNat) eCopyStageData)).comp
        (((const []).prod (computableInPolyTime_compactCopyStageSpec_materialize cat)).prod
          (const [])))
  have g2 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (ℕ × ℕ) =>
        TOp.identity q.2.1 [] [([], regVal q.1.1 q.1.2 q.2.2)])
      (encProd encP (encProd encUnary encUnary)) eTOp := by
    let encA := encProd encUnary encUnary
    exact eTOp_identity_polyTime (snd encP encA).fst' (const [])
      ((cons (encProd (encList encNat) encUnary)).comp
        (((const []).prod
          (regVal_polyTime (fst encP encA).fst' (fst encP encA).snd' (snd encP encA).snd')).prod
          (const [])))
  have g3 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × List (Option ℕ) => TOp.rekey q.2)
      (encProd encP (encList (encOption encUnary))) eTOp :=
    eTOp_rekey_polyTime (snd encP (encList (encOption encUnary)))
  have g4 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (ℕ × LocalRecipe.Route) => TOp.append q.2.1 q.2.2)
      (encProd encP (encProd encUnary eRoute)) eTOp :=
    eTOp_append_polyTime (snd encP (encProd encUnary eRoute)).fst'
      (snd encP (encProd encUnary eRoute)).snd'
  have h := eCompactOp_elim_polyTime (encP := encP) (encE := eTOp) g0 g1 g2 g3 g4
  convert h using 1
  funext ⟨⟨b, rs⟩, op⟩
  cases op <;> rfl

/-- **Compact local decoding is polynomial-time** in the unary fuel `root`, the encoded compact
head, and the halo bits. -/
theorem computableInPolyTime_decodeCompactRecipe (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : ℕ × CompactHead × List Bool => decodeCompactRecipe cat p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd eCompactHead encBits)) eLocalRecipe := by
  let enc := encProd encUnary (encProd eCompactHead encBits)
  have hroot := fst encUnary (encProd eCompactHead encBits)
  have hbound : ComputableInPolyTime (fun p : ℕ × CompactHead × List Bool => p.1 ^ 10)
      enc encUnary := (unary_pow 10).comp hroot
  have hhead := (snd encUnary (encProd eCompactHead encBits)).fst'
  have hhalo := (snd encUnary (encProd eCompactHead encBits)).snd'
  have hregs : ComputableInPolyTime
      (fun p : ℕ × CompactHead × List Bool => runCompactRegs (p.1 ^ 10) p.2.2 p.2.1.1)
      enc (encList encNat) :=
    computableInPolyTime_runCompactRegs.comp ((hbound.prod hhalo).prod hhead.fst')
  have hops : ComputableInPolyTime
      (fun p : ℕ × CompactHead × List Bool =>
        p.2.1.2.map (CompactOp.materialize cat (p.1 ^ 10)
          (runCompactRegs (p.1 ^ 10) p.2.2 p.2.1.1)))
      enc (encList eTOp) :=
    mapWithInput hhead.snd'
      ((computableInPolyTime_compactOp_materialize cat).comp
        (((hbound.comp (fst enc eCompactOp)).prod (hregs.comp (fst enc eCompactOp))).prod
          (snd enc eCompactOp)))
  exact computableInPolyTime_evalOps.comp ((const []).prod hops)

/-- **Full compact local verdict is polynomial-time**: decodes `CompactHead` with unary fuel
`root`, builds the owner plan from `OwnerConsts`, seeds, shift, and literal windows, checks
`ownerVerdictRoot` with binary clock `clockBin`, and verifies `recipeVerdict` with binary witness
cap `capBin`. -/
theorem computableInPolyTime_compactLocalVerdict (cat : CompactCatalog) (bucket relay : Desc) :
    ComputableInPolyTime
      (fun p :
          ((ℕ × ℕ × ℕ) × (CompactHead × List Bool) × (List ℕ × List Bool) ×
            (OwnerConsts × List (ℕ × List Bool) × List Bool × List (List Bool))) ×
          List Bool =>
        let root := p.1.1.1
        let clockBin := p.1.1.2.1
        let capBin := p.1.1.2.2
        let R := decodeCompactRecipe cat root p.1.2.1.1 p.1.2.1.2
        let plan := ownerPlan p.1.2.2.2.1 R p.1.2.2.2.2.1 p.1.2.2.2.2.2.1
          p.1.2.2.2.2.2.2
        recipeVerdict R (ownerVerdictRoot bucket relay clockBin root plan)
          (cappedValue 10 root capBin) p.1.2.2.1.1 p.1.2.2.1.2 p.2)
      (encProd
        (encProd (encProd encUnary (encProd encNat encNat))
          (encProd (encProd eCompactHead encBits)
            (encProd (encProd (encList encNat) encBits)
              (encProd eOwnerConsts
                (encProd (encList (encProd encNat encBits))
                  (encProd encBits (encList encBits)))))))
        encBits) encBool := by
  let encJob :=
    encProd (encProd encUnary (encProd encNat encNat))
      (encProd (encProd eCompactHead encBits)
        (encProd (encProd (encList encNat) encBits)
          (encProd eOwnerConsts
            (encProd (encList (encProd encNat encBits))
              (encProd encBits (encList encBits))))))
  have hjob := fst encJob encBits
  have hword := snd encJob encBits
  have hroot := hjob.fst'.fst'
  have hclockBin := hjob.fst'.snd'.fst'
  have hcapBin := hjob.fst'.snd'.snd'
  have hhead := hjob.snd'.fst'.fst'
  have hhalo := hjob.snd'.fst'.snd'
  have hclaim := hjob.snd'.snd'.fst'.fst'
  have hrec := hjob.snd'.snd'.fst'.snd'
  have hown := hjob.snd'.snd'.snd'
  have hR := (computableInPolyTime_decodeCompactRecipe cat).comp (hroot.prod (hhead.prod hhalo))
  have hplan := ownerPlan_polyTime hown.fst' hR hown.snd'.fst' hown.snd'.snd'.fst'
    hown.snd'.snd'.snd'
  refine recipeVerdict_polyTime hR (cappedValue_polyTime 10 hroot hcapBin)
    hclaim hrec hword ?_
  exact ownerVerdictRoot_polyTime bucket relay hclockBin hroot hplan
    ((bitsTakeWithInput hword (LocalRecipe.hidden_polyTime hR)).prod hrec)

end MaterializePolyTime

/-! ### `W`-free size bound on `eCompactHead` -/

section SizeBounds

/-- Every structural natural in a compact register instruction is at most `M`, every list has
length at most `L`, and every binary `.const v` has bit-length at most `B`. -/
def CompactReg.Bounded (M L B : ℕ) : CompactReg → Prop
  | .word pos => pos.length ≤ L ∧ ∀ i ∈ pos, i ≤ M
  | .const val => val.size ≤ B
  | .sum rs => rs.length ≤ L ∧ ∀ r ∈ rs, r ≤ M
  | .balanced r p i => r ≤ M ∧ p ≤ M ∧ i ≤ M
  | .gridCopies rs d => rs.length ≤ L ∧ (∀ r ∈ rs, r ≤ M) ∧ d ≤ M
  | .gridDir v c p => v ≤ M ∧ c ≤ M ∧ p ≤ M
  | .linear m c a => m ≤ M ∧ c ≤ M ∧ a ≤ M
  | .mul a b => a ≤ M ∧ b ≤ M
  | .sub a b => a ≤ M ∧ b ≤ M

/-- A bounded compact register instruction has encoding length linear in `L * M + B` (logarithmic
in `W`, with zero unary `W` dependence). -/
theorem length_eCompactReg_le {M L B : ℕ} {g : CompactReg} (hg : g.Bounded M L B) :
    (eCompactReg g).length ≤ 2 * (L * (2 * M + 1)) + 5 * M + B + 16 := by
  have hlist {l : List ℕ} (hl : l.length ≤ L) (hm : ∀ x ∈ l, x ≤ M) :
      (encList encUnary l).length ≤ L * (2 * M + 1) := by
    have h1 := length_encList_le_mul encUnary l (b := M) (by simpa [encUnary_apply] using hm)
    exact h1.trans (Nat.mul_le_mul_right _ hl)
  cases g <;>
    simp only [CompactReg.Bounded, eCompactReg_apply, eCompactReg_toSum, encSum,
      Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, List.length_cons,
      length_encProd, encUnary_apply, List.length_replicate, encNat_apply,
      Nat.size_eq_bits_len] at hg ⊢
  case' word | sum => have := hlist hg.1 hg.2
  case' gridCopies => have := hlist hg.1 hg.2.1
  all_goals omega

/-- A compact head whose register program is bounded by `(M, L, B)` and whose ops each encode
within `O_bound` bits has total length linear in `head.1.length * (L * M + B) +
head.2.length * O_bound`, with zero polynomial dependence on unary `W`. -/
theorem length_eCompactHead_le {M L B O_bound : ℕ} (head : CompactHead)
    (hregs : ∀ g ∈ head.1, g.Bounded M L B)
    (hops : ∀ op ∈ head.2, (eCompactOp op).length ≤ O_bound) :
    (eCompactHead head).length ≤
      2 * (head.1.length * (2 * (2 * (L * (2 * M + 1)) + 5 * M + B + 16) + 1)) + 1 +
        head.2.length * (2 * O_bound + 1) := by
  have h1 := length_encList_le_mul eCompactReg head.1 fun g hg => length_eCompactReg_le (hregs g hg)
  have h2 := length_encList_le_mul eCompactOp head.2 hops
  simp only [eCompactHead, length_encProd]
  omega

end SizeBounds

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

end
