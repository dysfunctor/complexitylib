/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryPath
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# The geometric count of the native torus entry choices

The native draw order is identified with the axis, prime-coordinate and comparison
word types of the Cartier entry evaluator. The caller's shared exponent words determine
the unsigned box test and the matrix indices delivered to the evaluator.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open FiniteField.Laurent

open Cslib.BitString Cslib.Probability CartierRow Turing.MultiTapeTM

private def drawBit (b : Bool) : Fin 2 := ⟨b.toNat, (Bool.toNat_le b).trans_lt (by decide)⟩

private theorem decide_drawBit (b : Bool) : decide ((drawBit b).val = 1) = b := by
  cases b <;> rfl

private theorem drawBit_decide (b : Fin 2) : drawBit (decide (b.val = 1)) = b := by
  fin_cases b <;> rfl

/-- Reindex a native draw vector as canonical little-endian torus words and a comparison word. -/
def torusDrawWordsEquiv {ι : Type*} {c b k : ℕ} (e : Option ι ≃ Fin c) :
    (Fin (c * (b * k) + k) → Fin 2) ≃
      ((Option ι → Fin b → BitString k) × BitString k) where
  toFun x := (fun l d z => decide ((x ((torusDrawOrder c b k).symm (.inl (e l, d, z)))).val = 1),
    fun z => decide ((x ((torusDrawOrder c b k).symm (.inr z))).val = 1))
  invFun x j := match torusDrawOrder c b k j with
    | .inl (l, d, z) => drawBit (x.1 (e.symm l) d z)
    | .inr z => drawBit (x.2 z)
  left_inv x := by
    funext j
    have h : (torusDrawOrder c b k).symm (torusDrawOrder c b k j) = j :=
      (torusDrawOrder c b k).symm_apply_apply j
    cases hj : torusDrawOrder c b k j with
    | inl triple =>
      obtain ⟨l, d, z⟩ := triple
      rw [hj] at h
      simp only [hj, Equiv.apply_symm_apply, h, drawBit_decide]
    | inr z =>
      rw [hj] at h
      simp only [hj, h, drawBit_decide]
  right_inv x := by
    apply Prod.ext
    · funext l d z
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, decide_drawBit]
    · funext z
      simp only [Equiv.apply_symm_apply, decide_drawBit]

/-- The copies in the caller's address map supply the boxed exponents and basis indices. -/
structure TorusEntryAddresses.Reads {c I M A : ℕ} (addr : TorusEntryAddresses c I M A)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (read : ℕ → Bool) : Prop where
  /-- Little-endian source basis index. -/
  sourceBasis : List.ofFn (read ∘ addr.sourceBasis) = fixed.source
  /-- Little-endian target basis index. -/
  targetBasis : List.ofFn (read ∘ addr.targetBasis) = fixed.target
  /-- Little-endian shifted source exponents. -/
  source : ∀ l, List.ofFn (read ∘ addr.source l) = (axis l).source
  /-- Little-endian shifted target exponents. -/
  target : ∀ l, List.ofFn (read ∘ addr.target l) = (axis l).target
  /-- Little-endian monomial exponents. -/
  monomial : ∀ l, List.ofFn (read ∘ addr.monomial l) = (axis l).monomial

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] {p a b : ℕ}
  [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The fixed axis parameters are computed from the actual geometric box at this entry. -/
@[expose] noncomputable def torusEntryAxis {c : ℕ} (e : Option ι ≃ Fin c)
    (u S H I M : ℕ) (i j : Index ι (Fin a) H) (μ : Option ι → ℕ) (l : Fin c) : PublicTorusAxis :=
  let N := Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ
  publicTorusAxisOfBits (entryCoordinateOfIndices (p ^ u) S N H i j μ (e.symm l)) I M []

/-- The native memory and draw layout generates the literal public inputs of the geometric
checker once the caller has written the two boxed indices and the monomial words. -/
theorem TorusEntryAddresses.entry_eq_publicTorusEntryOfGuesses {c I M : ℕ}
    (addr : TorusEntryAddresses c I M (Nat.clog 2 a)) (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (read : ℕ → Bool)
    (bits : Fin (c * (b * Nat.clog 2 p) + Nat.clog 2 p) → Fin 2) :
    let fixed := publicTorusEntryOfGuesses e B u S H W I M V i j μ
      (fun _ _ _ => false) code (fun _ => false)
    let axis := torusEntryAxis (k := k) (p := p) e u S H I M i j μ
    addr.Reads axis fixed read →
      addr.entry axis fixed b (Nat.clog 2 p) read bits =
        publicTorusEntryOfGuesses e B u S H W I M V i j μ
          (torusDrawWordsEquiv e bits).1 code (torusDrawWordsEquiv e bits).2 := by
  intro fixed axis hRead
  have hSource := hRead.sourceBasis
  have hTarget := hRead.targetBasis
  simp only [fixed, publicTorusEntryOfGuesses, Function.comp_def] at hSource hTarget
  simp only [TorusEntryAddresses.entry, PublicTorusLayout.read, TorusEntryAddresses.layout,
    PublicAxisLayout.read, List.map_ofFn, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    hSource, hTarget, fixed, publicTorusEntryOfGuesses, torusDrawWordsEquiv, Equiv.coe_fn_mk]
  congr 1
  apply congrArg List.ofFn
  funext l
  have hm := hRead.monomial l
  have hs := hRead.source l
  have ht := hRead.target l
  simp only [Function.comp_def] at hs ht hm
  simp only [hs, ht, hm, axis, torusEntryAxis, publicTorusAxisOfBits, Equiv.apply_symm_apply]

/-- The precompiled entry template depends on the shared addresses and the field circuit.
The selected matrix indices and monomial change only the words stored at those addresses. -/
theorem TorusEntryAddresses.nativePins_eq {c I M : ℕ}
    (addr : TorusEntryAddresses c I M (Nat.clog 2 a)) (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (code : List (ArithOp ℕ × List ℕ) × List ℕ)
    (i j i' j' : Index ι (Fin a) H) (μ μ' : Option ι → ℕ) :
    let pins (x y : Index ι (Fin a) H) (m : Option ι → ℕ) :=
      let fixed := publicTorusEntryOfGuesses e B u S H W I M V x y m
        (fun _ _ _ => false) code (fun _ => false)
      let axis := torusEntryAxis (k := k) (p := p) e u S H I M x y m
      (addr.layout axis b (Nat.clog 2 p)).nativePins fixed torusReadOrDraw
    pins i j μ = pins i' j' μ' := by
  simp only [PublicTorusLayout.nativePins, PublicTorusLayout.pins, TorusEntryAddresses.layout,
    axisPins, List.flatMap_def, List.map_ofFn, Function.comp_def, publicTorusEntryOfGuesses,
    rawTorusEntryOfGuesses, rawTorusEntryOfIndices, torusEntryAxis, publicTorusAxisOfBits,
    entryCoordinateOfIndices]

/-- Every canonical entry query has the same frame length as the compiled pin template. -/
theorem TorusEntryAddresses.nativePins_length_eq {c I M : ℕ}
    (addr : TorusEntryAddresses c I M (Nat.clog 2 a)) (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ)
    (words : Option ι → Fin b → BitString (Nat.clog 2 p)) (guess : BitString (Nat.clog 2 p)) :
    let fixed := publicTorusEntryOfGuesses e B u S H W I M V i j μ
      (fun _ _ _ => false) code (fun _ => false)
    let axis := torusEntryAxis (k := k) (p := p) e u S H I M i j μ
    let s := Nat.clog 2 p
    let pins := (addr.layout axis b s).nativePins fixed torusReadOrDraw
    pins.length = (encPublicTorusEntry
      (publicTorusEntryOfGuesses e B u S H W I M V i j μ words code guess)).length := by
  intro fixed axis s pins
  change ((addr.layout axis b s).nativePins fixed torusReadOrDraw).length = _
  rw [PublicTorusLayout.nativePins, List.length_map,
    (addr.layout axis b s).length_pins fixed (fun _ => false)]
  simp only [encPublicTorusEntry_apply, encPublicTorusEntryFields, Cslib.Encoding.length_encProd,
    PublicTorusLayout.read, TorusEntryAddresses.layout, PublicAxisLayout.read, s, axis, fixed,
    publicTorusEntryOfGuesses, torusEntryAxis, publicTorusAxisOfBits, rawTorusEntryOfGuesses,
    rawTorusEntryOfIndices, encBits_apply, List.length_ofFn, length_lowBits,
    Turing.MultiTapeTM.length_encList, List.map_ofFn, Function.comp_def, encPublicTorusAxis_apply,
    encPublicTorusAxisFields]

/-- The true mass of the native address path is the Cartier choice count divided by the size
of the full binary guess box, including the invalid field words discarded by the checker. -/
theorem TorusEntryAddresses.accept_mass {c I M : ℕ}
    (addr : TorusEntryAddresses c I M (Nat.clog 2 a)) (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (read : ℕ → Bool)
    (hI : 2 * H < 2 ^ I) (hM : ∀ l, μ l < 2 ^ M)
    (hcode : ∀ z guess,
      (rawTorusEntryOfIndices e B u S H W V i j μ z code guess).accepts =
        decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z)) :
    let fixed := publicTorusEntryOfGuesses e B u S H W I M V i j μ
      (fun _ _ _ => false) code (fun _ => false)
    let axis := torusEntryAxis (k := k) (p := p) e u S H I M i j μ
    let s := Nat.clog 2 p
    let R := c * (b * s) + s
    addr.Reads axis fixed read →
      ((PMF.uniformOfFintype (Fin R → Fin 2)).map
        fun bits => (addr.entry axis fixed b s read bits).raw.accepts) true =
          (Nat.card (BinaryPolynomialEntryChoices B u S H V g (fun l => (μ l : ℤ)) i j) :
            ENNReal) / 2 ^ R := by
  classical
  intro fixed axis s R hRead
  let entry := addr.entry axis fixed b s read
  let α := BinaryPolynomialEntryChoices B u S H V g (fun l => (μ l : ℤ)) i j
  let : Fintype α := Fintype.ofFinite _
  have h (bits : Fin R → Fin 2) : (entry bits).raw.accepts = true ↔
      (rawTorusEntryOfGuesses e B u S H W V i j μ
        (torusDrawWordsEquiv e bits).1 code (torusDrawWordsEquiv e bits).2).accepts = true := by
    rw [show entry bits = _ from addr.entry_eq_publicTorusEntryOfGuesses e B u S H W V i j μ
      code read bits hRead, publicTorusEntryOfGuesses_raw e B u S W I M V i j μ _ code _ hI hM]
  let equiv := ((torusDrawWordsEquiv e).subtypeEquiv h).trans
    (rawTorusEntryChoicesEquiv e B u S H W V g i j μ code hcode)
  rw [uniformEntry_accept_mass entry equiv, Nat.card_eq_fintype_card]

/-- For boxed source and target indices in shared memory and one correct raw field circuit,
one native entry block attains the exact binary Cartier acceptance count. -/
theorem exists_torusEntry_cartier_path :
    ∃ (r : ℕ) (program : List WordRAM.GuessFrame.Pin → ℕ → WordRAM.Code .exact (r + 4))
        (out : Fin (r + 4)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧ (∀ n, n + 1 ≤ L n) ∧
      (∀ pins start, (program pins start).size ≤ 4 * pins.length + (program [] 0).size) ∧
      ∀ {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] {p a b : ℕ}
        [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] {c I M : ℕ}
        (addr : TorusEntryAddresses c I M (Nat.clog 2 a)) (e : Option ι ≃ Fin c)
        (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
        (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
        (g : ι → MvPolynomial (Option ι) k) (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
        (code : List (ArithOp ℕ × List ℕ) × List ℕ) (read : ℕ → Bool)
        (w start : ℕ) (x : WordRAM.Data (r + 4)),
        let fixed := publicTorusEntryOfGuesses e B u S H W I M V i j μ
          (fun _ _ _ => false) code (fun _ => false)
        let axis := torusEntryAxis (k := k) (p := p) e u S H I M i j μ
        let s := Nat.clog 2 p
        let R := c * (b * s) + s
        let pins := (addr.layout axis b s).nativePins fixed torusReadOrDraw
        let n := pins.length
        addr.Reads axis fixed read → 2 * H < 2 ^ I → (∀ l, μ l < 2 ^ M) →
        (∀ z guess, (rawTorusEntryOfIndices e B u S H W V i j μ z code guess).accepts =
          decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z)) →
        WordRAM.Fits w (start + L n) →
        (∀ t, WordRAM.GuessFrame.Pin.read t ∈ pins → t < start ∧ x.mem t = (read t).toNat) →
        ∃ law : PMF Bool, WordRAM.ExecRandLaw w (program pins start) x
            (fun y => ∀ t, t < start ∨ start + L n ≤ t → y.mem t = x.mem t)
            (T n) R (fun y => decide (y.regs out = 1)) law ∧
          WordRAM.RegisterTrace.BinaryChoice.AtDepth R (WordRAM.codeComp w (program pins start) x) ∧
          law true = (Nat.card (BinaryPolynomialEntryChoices B u S H V g
            (fun l => (μ l : ℤ)) i j) : ENNReal) / 2 ^ R := by
  obtain ⟨r, program, out, T, L, hT, hL, hLmin, hSize, hRun⟩ :=
    exists_publicTorusEntry_address_path
  refine ⟨r, program, out, T, L, hT, hL, hLmin, hSize, ?_⟩
  intro ι k _ _ _ _ p a b _ _ _ c I M addr e B u S H W V g i j μ code read w start x
    fixed axis s R pins n hRead hI hM hcode hfit hmem
  obtain ⟨hLaw, hDepth⟩ := hRun addr axis fixed b s w start x read hfit hmem
  exact ⟨_, hLaw, hDepth, addr.accept_mass e B u S H W V g i j μ code read hI hM hcode hRead⟩

end Cslib.Circuits.Arithmetic.ParseTable

end
