/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityGuessBits
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecode
public import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Halo words as registers of the union halo

The halo guess bits of a terminal position depend on the placement history, hence on the layout
bits. A constant head must instead read a fixed set of guess bits. The union halo of a terminal
position is the union, over every choice of layout bits, of the halo guess bits of the placement
history with these layout bits. It depends only on the root level, the initial word width and the
position. There are at most `2 ^ (k * |degrees|)` choices of layout bits, so the union halo is
at most that many times larger than one halo.

Every word that a placement history reads at a terminal position (a column of a shrinking row of
its row halo or a raw refresh index of one of its read regions, at some block) occupies a run of
bits of the charged guess tape, least significant bit first. These bits lie in the union halo,
so the word is the value of a register (`Recipe.Reg.word`) on the guess tape restricted to the
union halo. The positions of this register depend only on the word, not on the history.

## Main definitions

* `BlockTables.IterationWord`: the words of a charged iteration tape, block by block.
* `BlockTables.tapeWord`: the value of a word in an iteration tape.
* `BlockTables.wordBits`: the bits of a word in the charged guess tape, least significant first.
* `BlockTables.VertexIteration.haloWords`, `BlockTables.VertexIteration.HaloWord`: the words read
  by a placement history.
* `BlockTables.unionHalo`, `BlockTables.unionEmbedding`: the union halo and its enumeration.
* `BlockTables.wordPos`: the positions of a word in the guess tape restricted to the union halo.

## Main results

* `BlockTables.lsbValue_wordBits`: the bits of a word give its decoded value.
* `BlockTables.VertexIteration.haloGuessBits_subset_unionHalo`: every halo lies in the union.
* `BlockTables.card_unionHalo_le`: the size of the union halo.
* `BlockTables.VertexIteration.eval_wordPos`: a halo word is the value of its register.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- A shrinking history has one layout bit per shrinking level. -/
theorem length_layouts : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {B : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (h : ShrinkVertexHistory port suffix js A B), h.layouts.length = js.length
  | _, _, _, _, .nil _ => rfl
  | _ :: _, _, _, _, .cons _ rest => by simp [layouts, length_layouts rest]

end ShrinkVertexHistory

namespace PlacementTable.NativeBlock

open BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D))

/-- **A decoded block word is the number of its bits.** Word `i` of a block tape decoded from the
bits `c` is the number, least significant bit first, of the run of bits of word `i`. -/
theorem visitOrder_blockBits_symm {r n Wd : ℕ}
    (c : BitString (headWords T r n * stageBits T Wd)) (i : Fin (headWords T r n)) :
    visitOrder v e r n ((blockBits v e r n Wd).symm c).val i =
      (BitString.equivFin _ fun j => c (finProdFinEquiv (i, j))).val := by
  simp [blockBits, SelectionDecoder.bitFields, Equiv.subtypeEquivOfSubtype,
    Equiv.subtypeEquiv]
  rfl

end PlacementTable.NativeBlock

namespace BlockTables

open PlacementTable.NativeBlock

section Words

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- **The words of a charged iteration tape.** A word of the first block (in the visit order of
`visitOrder`), or a word of the remaining blocks. -/
def IterationWord (r : ℕ) : ℕ → ℕ → Type
  | 0, _ => Empty
  | k + 1, n => Fin (headWords T (T.inputLanes r k) n) ⊕ IterationWord r k (T.nextBases n)

/-- A bit of the first block of a charged guess tape. -/
def headBit {r k n Wd : ℕ} (p : Fin (headWords T (T.inputLanes r k) n * stageBits T Wd)) :
    Fin (guessBitCharge T r (k + 1) n Wd) :=
  Fin.castAdd (guessBitCharge T r k (T.nextBases n) (T.fieldGrowth * (Wd + 1))) p

/-- A bit of the remaining blocks of a charged guess tape. -/
def tailBit {r k n Wd : ℕ}
    (p : Fin (guessBitCharge T r k (T.nextBases n) (T.fieldGrowth * (Wd + 1)))) :
    Fin (guessBitCharge T r (k + 1) n Wd) :=
  Fin.natAdd (headWords T (T.inputLanes r k) n * stageBits T Wd) p

/-- **The bits of a word.** The positions in the charged guess tape of initial word width `Wd`
of the bits of a word, least significant bit first. -/
def wordBits {r : ℕ} : {k n : ℕ} → (Wd : ℕ) → T.IterationWord r k n →
    List (Fin (guessBitCharge T r k n Wd))
  | 0, _, _, q => (q : Empty).elim
  | _ + 1, _, Wd, .inl i => List.ofFn fun j : Fin (stageBits T Wd) =>
      T.headBit (finProdFinEquiv (i, j))
  | _ + 1, _, Wd, .inr q => (wordBits (T.fieldGrowth * (Wd + 1)) q).map T.tailBit

/-- The layout bits of `k` blocks of `m` shrinking levels, as a list of lists. -/
def layoutList {k m : ℕ} (f : Fin k → Fin m → Bool) : List (List Bool) :=
  List.ofFn fun i => List.ofFn (f i)

end Words

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

/-- **The value of a word** in an iteration tape. -/
def tapeWord : {k n : ℕ} → T.IterationTape r k n → T.IterationWord r k n → ℕ
  | 0, _, _, q => (q : Empty).elim
  | k + 1, n, t, .inl i => visitOrder v e (T.inputLanes r k) n t.1 i
  | _ + 1, _, t, .inr q => tapeWord t.2 q

@[simp] theorem tapeWord_inl {k n : ℕ} (t : T.IterationTape r (k + 1) n)
    (i : Fin (headWords T (T.inputLanes r k) n)) :
    tapeWord v e t (.inl i : T.IterationWord r (k + 1) n) =
      visitOrder v e (T.inputLanes r k) n t.1 i :=
  rfl

@[simp] theorem tapeWord_inr {k n : ℕ} (t : T.IterationTape r (k + 1) n)
    (q : T.IterationWord r k (T.nextBases n)) :
    tapeWord v e t (.inr q : T.IterationWord r (k + 1) n) = tapeWord v e t.2 q :=
  rfl

/-- **The bits of a word give its decoded value.** Read least significant bit first, the bits
of a word in a charged guess tape are the number of that word in the decoded iteration tape. -/
theorem lsbValue_wordBits : ∀ {k n : ℕ} (Wd : ℕ) (t : BitString (guessBitCharge T r k n Wd))
    (q : T.IterationWord r k n),
    BitString.lsbValue ((T.wordBits Wd q).map t) =
      tapeWord v e ((iterationBits v e r k n Wd).symm t).val q
  | 0, _, _, _, q => (q : Empty).elim
  | k + 1, n, Wd, t, .inl i => by
    rw [wordBits, List.map_ofFn, tapeWord_inl, iterationBits_symm_fst,
      visitOrder_blockBits_symm]
    exact BitString.lsbValue_ofFn _
  | _ + 1, _, Wd, t, .inr q => by
    rw [wordBits, List.map_map, tapeWord_inr, iterationBits_symm_snd]
    exact lsbValue_wordBits _ _ q

namespace VertexIteration

/-- **The words read by the halo.** The words, block by block, that a selected iteration of this
placement history reads to produce the widths of the terminal arcs `W` and the local data at the
terminal positions `X`: the columns of the shrinking rows of the row halo and the raw refresh
indices of the read regions of every block. -/
def haloWords : {k n : ℕ} → {L : Level n T.degree (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) T.degree r} → VertexIteration T r k L F →
    Set (Arc (T.outputBases k n) T.degree r) → Set (Fin (T.outputBases k n) × BitString r) →
    Set (T.IterationWord r k n)
  | _, _, _, _, .nil _, _, _ => ∅
  | _ + 1, _, _, _, .cons block rest, W, X =>
    (Sum.inl '' blockWords v e block (rest.need W X) {y | rest.place y ∈ X} :
        Set (Fin _ ⊕ _)) ∪
      Sum.inr '' haloWords rest W X

/-- **A halo word of a terminal position**: a word read at the terminal position `x`. -/
abbrev HaloWord {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F)
    (x : Fin (T.outputBases k n) × BitString r) : Type :=
  {q : T.IterationWord r k n // q ∈ history.haloWords v e ∅ {x}}

/-- **The bits of a halo word are halo bits.** -/
theorem mem_haloBits_of_mem_wordBits : ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) (Wd : ℕ)
    (W : Set (Arc (T.outputBases k n) T.degree r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) {q : T.IterationWord r k n}
    (_ : q ∈ history.haloWords v e W X) {p : Fin (guessBitCharge T r k n Wd)}
    (_ : p ∈ T.wordBits Wd q), p ∈ history.haloBits v e Wd W X
  | _, _, _, _, .nil _, _, _, _, _, hq, _, _ => hq.elim
  | _ + 1, _, _, _, .cons block rest, Wd, W, X, _, hq, _, hp => by
    rcases hq with ⟨i, hi, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [wordBits, List.mem_ofFn] at hp
      obtain ⟨j, rfl⟩ := hp
      exact Or.inl ⟨_, ⟨(i, j), ⟨hi, Set.mem_univ _⟩, rfl⟩, rfl⟩
    · simp only [wordBits, List.mem_map] at hp
      obtain ⟨p, hp, rfl⟩ := hp
      exact Or.inr ⟨p, mem_haloBits_of_mem_wordBits rest _ W X hq hp, rfl⟩

omit [Field K] [DecidableEq D] in
/-- A placement history has one list of layout bits per block. -/
theorem length_layouts : ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F),
    history.layouts.length = k
  | _, _, _, _, .nil _ => rfl
  | _ + 1, _, _, _, .cons _ rest => by simp [layouts, length_layouts rest]

omit [Field K] [DecidableEq D] in
/-- **The layout bits have a fixed shape**: one bit per block and shrinking level. -/
theorem exists_layoutList_eq : ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F),
    ∃ f : Fin k → Fin T.degrees.length → Bool, layoutList f = history.layouts
  | _, _, _, _, .nil _ => ⟨Fin.elim0, by simp [layoutList, layouts]⟩
  | _, _, _, _, .cons block rest => by
    obtain ⟨f, hf⟩ := exists_layoutList_eq rest
    have hl : block.layouts.length = T.degrees.length := block.shrinking.length_layouts
    refine ⟨Fin.cons (fun j => block.layouts.getD j false) f, ?_⟩
    simp only [layoutList, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, layouts] at hf ⊢
    refine congrArg₂ _ (List.ext_getElem (by simp [hl]) fun j h₁ h₂ => ?_) hf
    simp [List.getElem?_eq_getElem h₂]

end VertexIteration

/-! ### The union halo -/

open Classical in
/-- **The halo of some layout bits.** The halo guess bits of a terminal position for a placement
history from the root level `L` with the layout bits `l`, if there is one. -/
noncomputable def haloOfLayouts {k n : ℕ} (L : Level n T.degree (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (l : List (List Bool)) :
    Finset (Fin (guessBitCharge T r k n Wd)) :=
  if hl : ∃ p : (F : Level (T.outputBases k n) T.degree r) × VertexIteration T r k L F,
      p.2.layouts = l then
    hl.choose.2.haloGuessBits v e Wd x
  else ∅

/-- **The union halo of a terminal position.** The union, over every choice of layout bits, of
the halo guess bits of the placement history from `L` with these layout bits. It depends only on
the root level `L`, the initial word width `Wd` and the terminal position `x`. -/
noncomputable def unionHalo {k n : ℕ} (L : Level n T.degree (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) : Finset (Fin (guessBitCharge T r k n Wd)) :=
  Finset.univ.biUnion fun f : Fin k → Fin T.degrees.length → Bool =>
    haloOfLayouts v e L Wd x (layoutList f)

/-- The number of union halo bits of a terminal position. -/
noncomputable abbrev unionLength {k n : ℕ} (L : Level n T.degree (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) : ℕ :=
  (unionHalo v e L Wd x).card

/-- **The union halo bits in increasing order.** A job reads the guess tape `t` of a terminal
position `x` through `t ∘ unionEmbedding`. -/
noncomputable def unionEmbedding {k n : ℕ} (L : Level n T.degree (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    Fin (unionLength v e L Wd x) ↪o Fin (guessBitCharge T r k n Wd) :=
  (unionHalo v e L Wd x).orderEmbOfFin rfl

/-- **The index of a guess bit in the union halo**: its rank among the union halo bits, and the
number of union halo bits for a bit outside the union halo. -/
noncomputable def unionIndex {k n : ℕ} (L : Level n T.degree (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (p : Fin (guessBitCharge T r k n Wd)) : ℕ :=
  if hp : p ∈ unionHalo v e L Wd x then
    (((unionHalo v e L Wd x).orderIsoOfFin rfl).symm ⟨p, hp⟩ : ℕ)
  else unionLength v e L Wd x

/-- **The positions of a word** in the guess tape restricted to the union halo, least
significant bit first. They depend only on the root level, the initial word width, the terminal
position and the word. -/
noncomputable def wordPos {k n : ℕ} (L : Level n T.degree (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (q : T.IterationWord r k n) : List ℕ :=
  (T.wordBits Wd q).map (unionIndex v e L Wd x)

theorem unionIndex_le {k n : ℕ} (L : Level n T.degree (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (p : Fin (guessBitCharge T r k n Wd)) :
    unionIndex v e L Wd x p ≤ unionLength v e L Wd x := by
  unfold unionIndex
  split
  · exact (Fin.isLt _).le
  · exact le_rfl

/-- **Reading a union halo bit.** At the index of a union halo bit, the guess tape restricted to
the union halo holds that bit. -/
theorem getD_unionIndex {k n : ℕ} (L : Level n T.degree (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (t : BitString (guessBitCharge T r k n Wd))
    {p : Fin (guessBitCharge T r k n Wd)} (hp : p ∈ unionHalo v e L Wd x) :
    (List.ofFn (t ∘ unionEmbedding v e L Wd x)).getD (unionIndex v e L Wd x p) false = t p := by
  set s := unionHalo v e L Wd x
  set j := (s.orderIsoOfFin rfl).symm ⟨p, hp⟩
  have hj : unionIndex v e L Wd x p = j := by
    rw [unionIndex, dite_eq_left hp]
  have hp' : s.orderEmbOfFin rfl j = p := by
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hl : (j : ℕ) < (List.ofFn (t ∘ unionEmbedding v e L Wd x)).length := by
    rw [List.length_ofFn]
    exact j.isLt
  rw [hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
    List.getElem_ofFn, Function.comp_apply]
  exact congrArg t hp'

namespace VertexIteration

/-- The halo of the layout bits of a placement history is its halo. -/
theorem haloOfLayouts_layouts {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    haloOfLayouts v e L Wd x history.layouts = history.haloGuessBits v e Wd x := by
  have hl : ∃ p : (F : Level (T.outputBases k n) T.degree r) × VertexIteration T r k L F,
      p.2.layouts = history.layouts := ⟨⟨F, history⟩, rfl⟩
  rw [haloOfLayouts, dite_eq_left hl]
  exact haloGuessBits_eq_of_layouts v e _ history hl.choose_spec Wd x

/-- **Every halo lies in the union halo.** -/
theorem haloGuessBits_subset_unionHalo {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    history.haloGuessBits v e Wd x ⊆ unionHalo v e L Wd x := by
  obtain ⟨f, hf⟩ := history.exists_layoutList_eq
  intro i hi
  refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, ?_⟩
  rwa [hf, haloOfLayouts_layouts]

/-- **The bits of a halo word lie in the union halo.** -/
theorem mem_unionHalo_of_mem_wordBits {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) {Wd : ℕ}
    {x : Fin (T.outputBases k n) × BitString r} {q : T.IterationWord r k n}
    (hq : q ∈ history.haloWords v e ∅ {x}) {p : Fin (guessBitCharge T r k n Wd)}
    (hp : p ∈ T.wordBits Wd q) : p ∈ unionHalo v e L Wd x :=
  history.haloGuessBits_subset_unionHalo v e Wd x
    ((history.mem_haloGuessBits v e Wd x p).mpr
      (history.mem_haloBits_of_mem_wordBits v e Wd ∅ {x} hq hp))

/-- **The positions of a halo word lie in the union halo.** -/
theorem lt_of_mem_wordPos {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) {Wd : ℕ}
    {x : Fin (T.outputBases k n) × BitString r} {q : T.IterationWord r k n}
    (hq : q ∈ history.haloWords v e ∅ {x}) {i : ℕ} (hi : i ∈ wordPos v e L Wd x q) :
    i < unionLength v e L Wd x := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
  rw [unionIndex, dite_eq_left (history.mem_unionHalo_of_mem_wordBits v e hq hp)]
  exact Fin.isLt _

/-- **A halo word is the value of its register.** On the guess tape restricted to the union
halo, the register reading the positions of a word read by a placement history at a terminal
position holds the number of that word in the decoded iteration tape. -/
theorem eval_wordPos_of_mem {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) {Wd : ℕ}
    {x : Fin (T.outputBases k n) × BitString r} {q : T.IterationWord r k n}
    (hq : q ∈ history.haloWords v e ∅ {x}) (t : BitString (guessBitCharge T r k n Wd))
    (rs : List ℕ) :
    (Recipe.Reg.word (wordPos v e L Wd x q)).eval (List.ofFn (t ∘ unionEmbedding v e L Wd x))
        rs = tapeWord v e ((iterationBits v e r k n Wd).symm t).val q := by
  rw [Recipe.Reg.eval_word, wordPos, List.map_map, ← lsbValue_wordBits]
  congr 1
  exact List.map_congr_left fun p hp =>
    getD_unionIndex v e L Wd x t (history.mem_unionHalo_of_mem_wordBits v e hq hp)

/-- **A halo word is the value of its register**, for a halo word of a terminal position. -/
theorem eval_wordPos {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) {Wd : ℕ}
    {x : Fin (T.outputBases k n) × BitString r} (q : history.HaloWord v e x)
    (t : BitString (guessBitCharge T r k n Wd)) (rs : List ℕ) :
    (Recipe.Reg.word (wordPos v e L Wd x q.val)).eval
        (List.ofFn (t ∘ unionEmbedding v e L Wd x)) rs =
      tapeWord v e ((iterationBits v e r k n Wd).symm t).val q.val :=
  history.eval_wordPos_of_mem v e q.property t rs

end VertexIteration

/-- **The size of the union halo.** At most `2 ^ (k * |degrees|)` choices of layout bits, each
with at most the halo guess bits bounded by `card_haloGuessBits_le`. -/
theorem card_unionHalo_le {k n : ℕ} (L : Level n T.degree (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    unionLength v e L Wd x ≤ 2 ^ (k * T.degrees.length) *
      (k * blockRowFactor T.port T.degrees * T.iterationFactor ^ k *
        (8 + 2 ^ T.port * Fintype.card D) * (stageBits T Wd + k * growthBits T)) := by
  have hc : Fintype.card (Fin k → Fin T.degrees.length → Bool) =
      2 ^ (k * T.degrees.length) := by
    simp [← pow_mul, Nat.mul_comm]
  rw [← hc, ← Finset.card_univ]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun f _ => ?_
  unfold haloOfLayouts
  split
  · exact VertexIteration.card_haloGuessBits_le v e _ Wd x
  · exact Nat.zero_le _

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
