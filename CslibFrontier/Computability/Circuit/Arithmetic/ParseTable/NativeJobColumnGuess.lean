/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeColumnGuessCopy
public import CslibFrontier.Computability.WordRAM.Trace.NativeJobPrefix
import all CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-! # Exact native guess and copy before a job-bearing column controller -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnGuess

open WordRAM WordRAM.GuessFrame Cslib.Probability WordRAM.RegisterTrace.BinaryChoice
open CartierRow NativeBoundary
open NativeColumnGuess (Raw RawValid choicesEquiv words)
open NativeColumnGuessCopy (verdict)

/-- Compile the original packed draw and checked copy in the low bank. -/
def code (q : ℕ) : Code .exact (61 + q) :=
  (PackedWords.checked NativeColumnGuessCopy.code).rename (Fin.castAdd q)

/-- Place the original verifier bank and the extra controller registers beside each
other on one shared physical memory. -/
@[expose] def initial {q : ℕ} (w h b H L base : ℕ) (P : DescriptionCopy.Append.Layout)
    (x : Data q) : Data (61 + q) :=
  let left := PackedWords.checkedInput w base (words h)
    (NativeColumnGuessCopy.initial h b H L base P x.mem)
  ⟨Fin.append left.regs x.regs, x.mem⟩

/-- The emitted accept bit and a preserved zero for a real flat branch. -/
abbrev accept (q : ℕ) : Fin (61 + q) := Fin.castAdd q (Fin.castAdd 8 verdict)

/-- The packed writer retains its zero register. -/
abbrev zero (q : ℕ) : Fin (61 + q) := Fin.castAdd q (Fin.natAdd 53 (3 : Fin 8))

section Prefix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r w dw h b H L q : ℕ}

private theorem guessEnd_le {reserved : ℕ} (D : Stored r dw) (src base dest : ℕ)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved) :
    base + words h ≤ dest := by
  have hi := valid.exponentBefore
  change base + (h + 2) + h ≤ dest at hi
  simpa only [words, Nat.add_assoc] using hi

/-- The initial guess bank is bounded whenever its layout and the end of the guess fit. -/
theorem initial_bounded_of_layout {reserved base : ℕ} (P : DescriptionCopy.Append.Layout)
    (x : Data q) (hx : x.Bounded w) (valid : P.Valid w reserved)
    (hFit : Fits w (base + words h)) (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w)
    (hbpos : 0 < b) (hL : L < 2 ^ w) :
    (initial w h b H L base P x).Bounded w := by
  have hOne : Fits w 1 := hFit.of_le (by
    simp only [words]
    omega)
  have hSmall := NativeColumnGuessCopy.initial_bounded P x.mem hx.2 valid hFit hH hb hbpos hL
  have hLeft := PackedWords.checkedInput_bounded _ hSmall (hFit.of_le (Nat.le_add_right _ _))
    (hFit.of_le (Nat.le_add_left _ _)) hOne
  refine ⟨fun j => ?_, hx.2⟩
  refine Fin.addCases (motive := fun i =>
    Fits w ((initial w h b H L base P x).regs i)) ?_ ?_ j
  · intro i
    simpa only [initial, Fin.append_left] using hLeft.1 i
  · intro i
    simpa only [initial, Fin.append_right] using hx.1 i

/-- The actual prefix registers fit in the original word when the copy layout fits. -/
theorem initial_bounded {reserved : ℕ} (D : Stored r dw) (target : Index ι (Fin b) H)
    (src base dest : ℕ) (x : Data q) (hx : x.Bounded w)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved) :
    (initial w h b H L base (NativeColumnGuessCopy.layout D h src base dest) x).Bounded w := by
  have he := guessEnd_le D src base dest valid
  have hz : Fits w (dest + reserved) := valid.end_fits
  have hFit : Fits w (base + words h) := hz.of_le (by omega)
  exact initial_bounded_of_layout _ x hx valid hFit hH hb (Nat.zero_lt_of_lt target.2.isLt) hL

open PackedWords (orderedBits wordsState wordsLoop_exec wordsState_mem checkedInput install
  install_injective replicateFin_eval replicateFin_depth orderedBits_depth orderedBits_eval) in
/-- The actual prefix is one draw over the full raw-array type followed by a
deterministic check and conditional copy. It leaves the downstream registers
in place and exposes the real prepared memory for every accepted draw. -/
theorem exact_prefix {reserved : ℕ} (D : Stored r dw) (param : ι ≃ Fin h)
    (target : Index ι (Fin b) H) (src base dest : ℕ) (x : Data q)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved)
    (hMem : ∀ j, Fits w (x.mem j))
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      x.mem (src + j) = (description D param target)[j]?.getD 0) :
    let P := NativeColumnGuessCopy.layout D h src base dest
    let start := initial w h b H L base P x
    ∃ (draw : ProbComp (Raw w h)) (state : Raw w h → Data (61 + q) × ℕ),
      ExecRand w (code q) start (state <$> draw) ∧
      AtDepth (w * words h) draw ∧ draw.eval = PMF.uniformOfFintype (Raw w h) ∧
      ∀ raw, (state raw).2 ≤ PackedWords.ticks w (words h) + NativeColumnGuessCopy.ticks h P ∧
        (state raw).1.regs (accept q) = (decide (RawValid b H L raw)).toNat ∧
        (state raw).1.regs (zero q) = 0 ∧
        (∀ j : Fin q, (state raw).1.regs (Fin.natAdd 61 j) = x.regs j) ∧
        ∀ hr : RawValid b H L raw,
          let chosen := choicesEquiv param hH hb hL ⟨raw, hr⟩
          Prepared D param target chosen.1 (fun j => chosen.2.val (param j)) P
            (install x.mem base raw) (state raw).1.mem := by
  classical
  intro P start
  let draw : ProbComp (Raw w h) :=
    OracleComp.replicateFin (words h) (orderedBits w)
  let s0 : PackedWords.State := ⟨base, words h, 0, 0, x.mem⟩
  let gd (raw : Raw w h) := (wordsState s0 raw).data w
  let small := NativeColumnGuessCopy.initial h b H L base P x.mem
  let prep := checkedInput w base (words h) small
  let guessBank : Fin 8 → Fin 61 := Fin.natAdd 53
  let copyBank : Fin 53 → Fin 61 := Fin.castAdd 8
  have hBase := guessEnd_le D src base dest valid
  have hEnd : Fits w (dest + reserved) := valid.end_fits
  have hFit : Fits w (base + words h) := hEnd.of_le (by omega)
  have hGuessStart : prep.comap guessBank = s0.data w := by
    apply Data.ext
    · funext j
      simp only [prep, guessBank, checkedInput, Data.banks, Data.comap_regs, Fin.addCases_right]
      rfl
    · rfl
  have hDraw : ExecRand w PackedWords.code (s0.data w)
      ((fun raw => (gd raw, PackedWords.ticks w (words h))) <$> draw) :=
    wordsLoop_exec (words h) s0 le_rfl rfl hFit
  have hRenamed := (hGuessStart.symm ▸ hDraw).rename (Fin.natAdd_injective 8 53)
  let installed (raw : Raw w h) := install x.mem base raw
  let fetched (raw : Raw w h) := (gd raw).extend guessBank prep
  have hFetched (raw : Raw w h) : (fetched raw).mem = installed raw :=
    wordsState_mem s0 raw
  have hInj : Function.Injective fetched := by
    intro a b he
    exact install_injective x.mem base ((hFetched a).symm.trans
      ((congrArg Data.mem he).trans (hFetched b)))
  have hSep (i : Fin 8) (j : Fin 53) : guessBank i ≠ copyBank j := by
    intro h
    have he : 53 + i.val = j.val := congrArg Fin.val h
    omega
  have hCopyStart (raw : Raw w h) :
      (fetched raw).comap copyBank = ⟨small.regs, installed raw⟩ := by
    apply Data.ext
    · funext j
      exact (Data.extend_regs_of_notMem (gd raw) prep
        (by rintro ⟨i, hi⟩; exact hSep i j hi)).trans
        (by simp only [prep, copyBank, checkedInput, Data.banks, Fin.addCases_left])
    · exact hFetched raw
  have hCopy (raw : Raw w h) :
      ∃ (y : Data 53) (time : ℕ), time ≤ NativeColumnGuessCopy.ticks h P ∧
        Exec w NativeColumnGuessCopy.code ⟨small.regs, installed raw⟩ y time ∧
        y.regs verdict = (decide (RawValid b H L raw)).toNat ∧
        ∀ hr : RawValid b H L raw,
          let chosen := choicesEquiv param hH hb hL ⟨raw, hr⟩
          Prepared D param target chosen.1 (fun j => chosen.2.val (param j)) P
            (installed raw) y.mem := by
    obtain ⟨y, ⟨time, ht, he⟩, hv, _, hp⟩ :=
      NativeColumnGuessCopy.verify D param target src base dest x.mem raw hH hb hL
        valid hMem hOld hDesc
    refine ⟨y, time, ht, ?_, hv, hp⟩
    rw [NativeColumnGuessCopy.initial_replace_mem]
    exact he
  choose result used hUsed hResult hVerdict hPrepared using hCopy
  let copied (raw : Raw w h) := (result raw).extend copyBank (fetched raw)
  let tail (y : Data 61) : ProbComp (Data 61 × ℕ) :=
    if he : ∃ raw, fetched raw = y then pure (copied he.choose, used he.choose)
    else pure (y, 0)
  have hTail (raw : Raw w h) : tail (fetched raw) = pure (copied raw, used raw) := by
    let he : ∃ a, fetched a = fetched raw := ⟨raw, rfl⟩
    unfold tail
    rw [dite_eq_left he, hInj he.choose_spec]
  have hGuessExec : ExecRand w (PackedWords.code.rename guessBank) prep
      ((fun raw => (fetched raw, PackedWords.ticks w (words h))) <$> draw) := by
    simpa only [Functor.map_map, Function.comp_def] using hRenamed
  have hChecked := ExecRand.seq (m₂ := tail) hGuessExec (by
    intro z hz
    obtain ⟨raw, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    rw [hTail]
    have he := ((hCopyStart raw).symm ▸ (hResult raw).execRand).rename (Fin.castAdd_injective 53 8)
    simpa only [map_pure] using he)
  let counted (raw : Raw w h) := (copied raw, PackedWords.ticks w (words h) + used raw)
  have hSmall : ExecRand w (PackedWords.checked NativeColumnGuessCopy.code) prep
      (counted <$> draw) := by
    simpa only [PackedWords.checked, ← bind_pure_comp, bind_assoc, pure_bind, hTail, counted]
      using hChecked
  let bank : Fin 61 → Fin (61 + q) := Fin.castAdd q
  have hStart : start.comap bank = prep := by
    apply Data.ext
    · funext j
      exact Fin.append_left _ _ j
    · rfl
  let state (raw : Raw w h) := ((copied raw).extend bank start, (counted raw).2)
  have hExec : ExecRand w (code q) start (state <$> draw) := by
    have hRename := (hStart.symm ▸ hSmall).rename (Fin.castAdd_injective 61 q)
    rw [Functor.map_map] at hRename
    exact hRename
  refine ⟨draw, state, hExec, replicateFin_depth (orderedBits_depth w) _,
    replicateFin_eval (orderedBits_eval w) _, ?_⟩
  intro raw
  have hzero : (fetched raw).regs (guessBank PackedWords.zero) = 0 :=
    (Data.extend_regs_of_eq (Fin.natAdd_injective 8 53) (gd raw) prep _ _ rfl).trans rfl
  have hzero' : (copied raw).regs (guessBank PackedWords.zero) = 0 :=
    (Data.extend_regs_of_notMem (result raw) (fetched raw)
      (by rintro ⟨i, hi⟩; exact hSep _ _ hi.symm)).trans hzero
  refine ⟨Nat.add_le_add_left (hUsed raw) _,
    (Data.extend_regs_of_eq (Fin.castAdd_injective 61 q) (copied raw) start _ _ rfl).trans
      ((Data.extend_regs_of_eq (Fin.castAdd_injective 53 8) (result raw) (fetched raw)
        _ _ rfl).trans (hVerdict raw)),
    (Data.extend_regs_of_eq (Fin.castAdd_injective 61 q) (copied raw) start _ _ rfl).trans hzero',
    ?_, hPrepared raw⟩
  intro j
  have hn : ¬ ∃ i, bank i = Fin.natAdd 61 j := by
    rintro ⟨i, hi⟩
    have he : i.val = 61 + j.val := congrArg Fin.val hi
    omega
  exact (Data.extend_regs_of_notMem (copied raw) start hn).trans (Fin.append_right _ _ j)

end Prefix

end Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnGuess
