/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorTally
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeEntryFactor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.FlatEndpoint
import CslibFrontier.Computability.WordRAM.Multiword.Exact.Core
import CslibFrontier.Computability.WordRAM.ScratchInput
import CslibFrontier.Computability.WordRAM.ExactMemoryWindow.BoolCall
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.PMF.Map

/-!
# Native acceptance with the compressor monomial multiplicity

The program copies the caller's serialized tallies, draws a fixed-width
comparison word, and checks the prime-field residue. The public path checker
counts exactly that residue with unweighted and canonically padded slots.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.Probability Cslib.BitString Turing.MultiTapeTM

/-- Copy the caller's `length` bits in address order, then draw `width` fresh bits. -/
def compressorTallyPins (base length width : ℕ) : List GuessFrame.Pin :=
  (List.range length).map (fun j => .read (base + j)) ++ List.replicate width .choose

private theorem compressorTallyPins_length (base length width : ℕ) :
    (compressorTallyPins base length width).length = length + width := by
  simp [compressorTallyPins]

private theorem compressorTallyPins_choiceCount (base length width : ℕ) :
    GuessFrame.choiceCount (compressorTallyPins base length width) = width := by
  simp [GuessFrame.choiceCount, compressorTallyPins, List.filter_append, List.filter_map,
    Function.comp_def]

private theorem compressorTallyPins_read {base length width address : ℕ}
    (h : GuessFrame.Pin.read address ∈ compressorTallyPins base length width) :
    ∃ j < length, address = base + j := by
  simp only [compressorTallyPins, List.mem_append, List.mem_map, List.mem_range,
    List.mem_replicate, GuessFrame.Pin.read.injEq, reduceCtorEq, and_false, or_false] at h
  obtain ⟨j, hj, he⟩ := h
  exact ⟨j, hj, he.symm⟩

private theorem wordsOfPins_copiesThenChoices (addresses : List ℕ) (bits : List (Fin 2))
    (mem : ℕ → ℕ) :
    GuessFrame.wordsOfPins (addresses.map GuessFrame.Pin.read ++
      List.replicate bits.length .choose) bits mem = addresses.map mem ++ bits.map Fin.val := by
  induction addresses with
  | cons a addresses ih => simp [GuessFrame.wordsOfPins, ih]
  | nil =>
    induction bits with
    | nil => rfl
    | cons b bits ih =>
      have h : GuessFrame.wordsOfPins (List.replicate bits.length .choose) bits mem =
          bits.map Fin.val := by simpa only [List.map_nil, List.nil_append] using ih
      simp [List.replicate_succ, GuessFrame.wordsOfPins, h]

private def binaryDigitEquiv : Fin 2 ≃ Bool where
  toFun b := decide (b.val = 1)
  invFun b := ⟨b.toNat, (Bool.toNat_le b).trans_lt (by decide)⟩
  left_inv b := by fin_cases b <;> rfl
  right_inv b := by cases b <;> rfl

private theorem toNat_binaryDigit (b : Fin 2) : (binaryDigitEquiv b).toNat = b.val := by
  fin_cases b <;> rfl

private theorem uniform_tally_acceptance (p : ℕ) [Fact p.Prime]
    (terms : List CompressorTallyTerm) :
    let s := Nat.clog 2 p
    let check (bits : Fin s → Fin 2) :=
      (CompressorTally.mk p terms (List.ofFn (binaryDigitEquiv ∘ bits))).accepts
    ((PMF.uniformOfFintype (Fin s → Fin 2)).map check) true =
      ((compressorMonomial p terms).val : ENNReal) / 2 ^ s := by
  intro s check
  let e : (Fin s → Fin 2) ≃ Fin (2 ^ s) :=
    (Equiv.piCongrRight fun _ => binaryDigitEquiv).trans (BitString.equivFin s)
  let value := (compressorMonomial p terms).val
  have hVal : value ≤ 2 ^ s :=
    (ZMod.val_lt (compressorMonomial p terms)).le.trans (Nat.le_pow_clog Nat.one_lt_two p)
  have htest (bs : Fin s → Fin 2) : check bs = true ↔ (e bs).val < value := by
    change decide (ofBits (List.ofFn (binaryDigitEquiv ∘ bs)) <
      (CompressorTally.mk p terms (List.ofFn (binaryDigitEquiv ∘ bs))).residue) = true ↔ _
    rw [decide_eq_true_eq, CompressorTally.residue_eq_val, ofBits_ofFn]
    rfl
  let reduce : {n : Fin (2 ^ s) // n.val < value} ≃ Fin value := {
    toFun := fun x => ⟨x.val.val, x.property⟩
    invFun := fun x => ⟨⟨x.val, x.isLt.trans_le hVal⟩, x.isLt⟩
    left_inv := fun _ => Subtype.ext (Fin.ext rfl)
    right_inv := fun _ => Fin.ext rfl }
  have hcard := Nat.card_congr ((e.subtypeEquiv htest).trans reduce)
  rw [Nat.card_fin] at hcard
  rw [PMF.uniformOfFintype_map_apply, hcard]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rfl

private theorem exists_exactWordRAM_bool_frame {α : Type*} {f : α → Bool} {enc : α ↪ List Bool}
    (h : ComputableInPolyTime f enc Cslib.Encoding.encBool) :
    ∃ (r : ℕ) (code : ℕ → ℕ → Code .exact r) (out : Fin r) (T S : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded S ∧ (∀ n, n + 1 ≤ S n) ∧
      (∀ start n, (code start n).size = (code 0 0).size) ∧
      ∀ (a : α) w start (x : Data r),
        let input := (enc a).map Bool.toNat
        let n := (enc a).length
        Fits w (start + S n) →
        (∀ j ≤ n, x.mem (start + j) = (Data.init input : Data r).mem j) →
        ∃ y, ExecWithin w (code start n) x y (T n) ∧ y.regs out = (f a).toNat ∧
          ∀ j, j < start ∨ start + S n ≤ j → y.mem j = x.mem j := by
  obtain ⟨r, evaluate, out, T, S, hT, hS, hevaluate⟩ := h.exists_exactWordRAM_bool_window
  let reserve (n : ℕ) := S n + n + 1
  let span (n : ℕ) := n + 1 + reserve n
  let bank := List.ofFn (Fin.castAdd 2 : Fin r → Fin (r + 2))
  let time (n : ℕ) := (9 * reserve n + 8) + (1 + (bank.length + T n))
  let ib : Fin 8 → Fin (8 + (r + 2)) := Fin.castAdd (r + 2)
  let eb : Fin (r + 2) → Fin (8 + (r + 2)) := Fin.natAdd 8
  let code (start n : ℕ) :=
    let dst := start + n + 1
    ((ScratchInput.fromAddresses start dst (reserve n)).rename ib).seq
      (((Code.op (.const ExactMemoryWindow.base dst)).seq
        ((Multiword.Exact.clearCode bank).seq evaluate)).rename eb)
  refine ⟨8 + (r + 2), code, eb out, time, span, ?_, ?_, ?_, ?_, ?_⟩
  · unfold time reserve
    fun_prop
  · unfold span reserve
    fun_prop
  · intro n
    exact Nat.le_add_right _ _
  · intro start n
    simp only [code, ScratchInput.fromAddresses, Code.seq, Program.Code.size, Code.op,
      Code.size_rename]
  · intro a w start x input n hfit hframe
    let dst := start + n + 1
    have hLen : input.length = n := List.length_map _
    have hEnd : start + span n = dst + reserve n := by simp only [span, dst, Nat.add_assoc]
    have hDst : Fits w (dst + reserve n) := hEnd ▸ hfit
    have hbits : ∀ v ∈ input, Fits w v := by
      intro v hv
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hv
      exact hDst.of_le ((Bool.toNat_le bit).trans (by dsimp [dst]; omega))
    have hLoad := ScratchInput.exec_fromAddresses (start := start) (x.comap ib) input hDst hbits
      (by rw [hLen]; dsimp [reserve]; omega) (by rw [hLen]; exact Nat.lt_succ_self _)
      (fun j hj => hframe j (hj.trans_eq hLen))
    obtain ⟨y, hy, ⟨hym, -⟩, _⟩ := ExecWithin.rename_post (Fin.castAdd_injective 8 (r + 2)) hLoad
    change y.mem = ScratchInput.installPrefix x.mem ((Data.init input : Data 8).mem) dst (reserve n)
      at hym
    let yy := (y.comap eb).set ExactMemoryWindow.base dst
    have hBase : Fits w dst := hDst.of_le (Nat.le_add_right _ _)
    have hSetup : ExecWithin (B := .exact) w (.op (.const ExactMemoryWindow.base dst))
        (y.comap eb) yy 1 := ExecWithin.const hBase
    obtain ⟨z, hz, zero, hm, keep⟩ := Multiword.Exact.exec_clearCode (w := w) bank yy
    have hKeepBase : z.regs ExactMemoryWindow.base = dst := by
      rw [keep, show yy.regs ExactMemoryWindow.base = dst by simp [yy]]
      intro h
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
      exact i.isLt.ne (congrArg Fin.val hi)
    have hRegs (i : Fin r) : z.regs (i.castAdd 2) = 0 :=
      zero _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hge : S n ≤ reserve n := by dsimp [reserve]; omega
    obtain ⟨v, hv, hOut, hKeep⟩ := hevaluate a w dst z
      (hDst.of_le (Nat.add_le_add_left hge dst)).le
      hKeepBase hRegs (fun j hj => by
        rw [congrFun hm (dst + j)]
        change y.mem (dst + j) = _
        rw [hym, ScratchInput.installPrefix_read (hj.trans_le hge)]
        rfl)
    have hEval : ∃ v, ExecWithin w
        ((Code.op (.const ExactMemoryWindow.base dst)).seq
          ((Multiword.Exact.clearCode bank).seq evaluate)) (y.comap eb) v
          (1 + (bank.length + T n)) ∧
        v.regs out = (f a).toNat ∧ (∀ j, j < dst ∨ dst + S n ≤ j → v.mem j = y.mem j) := by
      exact ⟨v, hSetup.seq (hz.seq hv), hOut,
        fun j hj => (hKeep j hj).trans (congrFun hm j)⟩
    obtain ⟨u, hu, huPost, _⟩ := ExecWithin.rename_post
      (Fin.natAdd_injective (r + 2) 8) hEval
    refine ⟨u, hy.seq hu, huPost.1, ?_⟩
    intro j hj
    have hOutside : j < dst ∨ dst + reserve n ≤ j := by
      rw [← hEnd]
      exact hj.imp_left (fun hj => hj.trans_le (by dsimp [dst]; omega))
    have hmem : u.mem j = y.mem j := huPost.2 j
      (hOutside.imp_right ((Nat.add_le_add_left hge dst).trans ·))
    rw [hmem, hym, ScratchInput.installPrefix_outside hOutside]
/-- A native tally call preserves all caller words outside its disjoint reservation.
It draws exactly the comparison width and accepts with the normalized prime-field value. -/
theorem exists_native_compressorTally_path :
    ∃ (r : ℕ) (program : ℕ → ℕ → ℕ → Code .exact r) (out : Fin r) (T S : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded S ∧
      (∀ n, n + 1 ≤ S n) ∧
      (∀ base length width,
        (program base length width).size ≤ 4 * (length + width) + (program 0 0 0).size) ∧
      ∀ (p : ℕ) [Fact p.Prime] (terms : List CompressorTallyTerm) (base w : ℕ) (x : Data r),
        let source := compressorTallySource p terms
        let s := Nat.clog 2 p
        let n := source.length + s
        let start := base + source.length
        Fits w (start + S n) →
        (∀ j (hj : j < source.length), x.mem (base + j) = source[j].toNat) →
        ∃ law : PMF Bool,
          ExecRandLaw w (program base source.length s) x
            (fun y => ∀ j, j < start ∨ start + S n ≤ j → y.mem j = x.mem j)
            (T n) s (fun y => decide (y.regs out = 1)) law ∧
          AtDepth s (codeComp w (program base source.length s) x) ∧
          law true = ((compressorMonomial p terms).val : ENNReal) / 2 ^ s := by
  obtain ⟨r, call, out, T, S, hT, hS, hSmin, hSize, hRun⟩ :=
    exists_mixedFrameBool_path encCompressorTally CompressorTally.accepts
      (exists_exactWordRAM_bool_frame computableInPolyTime_compressorTally_accepts)
  let program (base length width : ℕ) :=
    call (compressorTallyPins base length width) (base + length)
  refine ⟨r + 4, program, out, T, S, hT, hS, hSmin, ?_, ?_⟩
  · intro base length width
    have hEmpty : compressorTallyPins 0 0 0 = [] := by simp [compressorTallyPins]
    simpa only [program, hEmpty, Nat.zero_add, compressorTallyPins_length] using
      hSize (compressorTallyPins base length width) (base + length)
  intro p _ terms base w x source s n start hfit hmem
  let pins := compressorTallyPins base source.length s
  have hs : GuessFrame.choiceCount pins = s := compressorTallyPins_choiceCount ..
  let e := Equiv.arrowCongr (finCongr hs) (Equiv.refl (Fin 2))
  let query (bs : Fin s → Fin 2) : CompressorTally :=
    ⟨p, terms, List.ofFn (binaryDigitEquiv ∘ bs)⟩
  have hSrc (j : ℕ) (hj : j < source.length) : x.mem (base + j) = source[j].toNat := hmem j hj
  have hReads (address : ℕ) (h : GuessFrame.Pin.read address ∈ pins) : address < start := by
    obtain ⟨j, hj, rfl⟩ := compressorTallyPins_read h
    exact Nat.add_lt_add_left hj _
  have hWords (bs : Fin (GuessFrame.choiceCount pins) → Fin 2) :
      GuessFrame.wordsOfPins pins (List.ofFn bs) x.mem =
        (encCompressorTally (query (e bs))).map Bool.toNat := by
    have hh : List.ofFn bs = List.ofFn (e bs) := List.ofFn_congr hs bs
    rw [hh]
    change GuessFrame.wordsOfPins (compressorTallyPins base source.length s)
      (List.ofFn (e bs)) x.mem = _
    have hlen : (List.ofFn (e bs)).length = s := List.length_ofFn
    unfold compressorTallyPins
    have hSplit : (List.range source.length).map (fun j => GuessFrame.Pin.read (base + j)) =
        ((List.range source.length).map (fun j => base + j)).map GuessFrame.Pin.read := by
      simp only [List.map_map, Function.comp_def]
    rw [hSplit, congrArg (fun n => List.replicate n GuessFrame.Pin.choose) hlen.symm,
      wordsOfPins_copiesThenChoices]
    simp only [query, encCompressorTally_eq_append, List.map_append, List.map_map, List.map_ofFn]
    congr 1
    · apply List.ext_getElem
      · simp [source]
      · intro j hj hj'
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
        exact hSrc j (by simpa only [List.length_map] using hj')
    · apply congrArg List.ofFn
      funext j
      simp only [Function.comp_apply, toNat_binaryDigit]
  have hlen : pins.length = n := compressorTallyPins_length ..
  have hFit : Fits w (start + S pins.length) := by rwa [hlen]
  obtain ⟨hLaw, hDepth⟩ := hRun pins (fun bs => query (e bs)) w start x hFit hReads hWords
  let law := (PMF.uniformOfFintype (Fin s → Fin 2)).map (fun bs => (query bs).accepts)
  have hlaw : (PMF.uniformOfFintype (Fin (GuessFrame.choiceCount pins) → Fin 2)).map
      (fun bs => (query (e bs)).accepts) = law := by
    dsimp only [law]
    rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    rfl
  refine ⟨law, ?_, ?_, uniform_tally_acceptance p terms⟩
  · simpa only [hlen, hs] using hLaw.congr_law hlaw
  · simpa only [hs] using hDepth

/-- At every sufficient public clock, the native tally program has exactly the prime-field
representative's number of checked accepting traces. The exponent frame is read-only. -/
theorem exists_completed_compressorTally_path :
    ∃ (r : ℕ) (program : ℕ → ℕ → ℕ → WordRAM.Program .exact r) (T S : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded S ∧
      (∀ n, n + 1 ≤ S n) ∧
      (∀ base length width,
        (program base length width).length ≤ 4 * (length + width) + (program 0 0 0).length) ∧
      ∀ (p : ℕ) [Fact p.Prime] (terms : List CompressorTallyTerm) (base w t : ℕ) (x : Data r),
        let source := compressorTallySource p terms
        let s := Nat.clog 2 p
        let n := source.length + s
        let start := base + source.length
        Fits w (start + S n) → x.Bounded w → T n ≤ t →
        (∀ j (hj : j < source.length), x.mem (base + j) = source[j].toNat) →
        Nat.card (CompletedEntryChoice w t (program base source.length s) x) =
          (compressorMonomial p terms).val := by
  obtain ⟨r, program, out, T, S, hT, hS, hSmin, hSize, hRun⟩ := exists_native_compressorTally_path
  refine ⟨r, fun base length width => (program base length width).program out,
    fun n => T n + 1, S, by fun_prop, hS, hSmin, ?_, ?_⟩
  · intro base length width
    simpa only [Code.length_program, Nat.add_assoc] using
      (Nat.add_le_add_right (hSize base length width) 1)
  intro p _ terms base w t x source s n start hfit hx ht hmem
  obtain ⟨law, hLaw, hDepth, hTrue⟩ := hRun p terms base w x hfit hmem
  have hCount := hLaw.program_count hDepth out ht entryAccepted (by intro y _; rfl) true
  rw [hTrue, ENNReal.div_mul_cancel (by simp) (by simp)] at hCount
  rw [card_completedEntryChoice, completedEntryCount_eq hx]
  exact_mod_cast hCount

end Cslib.Circuits.Arithmetic.ParseTable

end
