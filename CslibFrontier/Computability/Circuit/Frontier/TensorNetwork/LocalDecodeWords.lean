/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IterationHaloBits
public import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftChargedBits

/-!
# Halo words as registers of the union halo

The halo guess bits of a terminal position (`BlockTables.VertexIteration.haloGuessBits`) depend
on the placement history, hence on its layout bits. A head that does not know the history must
read a fixed set of guess bits instead. The union halo of a terminal position is the union, over
every choice of layout bits, of the halo guess bits of the placement history with these layout
bits. It does not depend on the placement history.

A word of a charged iteration tape (a column of a shrinking row or a raw refresh index, at some
block) occupies a run of bits of the charged guess tape, least significant bit first
(`BlockTables.wordBits`). For a word that the placement history reads at a terminal position,
these bits lie in the union halo. So the value of the word in the decoded tape is the value, least
significant bit first, of the guess tape restricted to the union halo at the positions
`BlockTables.wordPos`, which depend on the word but not on the history.

## Main definitions

* `BlockTables.IterationWord`: the words of a charged iteration tape, block by block.
* `BlockTables.tapeWord`: the value of a word in an iteration tape.
* `BlockTables.wordBits`: the bits of a word in the charged guess tape, least significant first.
* `BlockTables.VertexIteration.haloWords`: the words read by a placement history.
* `BlockTables.unionHalo`, `BlockTables.unionEmbedding`: the union halo and its enumeration.
* `BlockTables.wordPos`: the positions of a word in the guess tape restricted to the union halo.

## Main results

* `BlockTables.VertexIteration.exists_ofFn_eq_layouts`: the layout bits of a placement history
  have one bit per block and shrinking level.
* `BlockTables.VertexIteration.lsbValue_wordPos_of_mem`: a halo word is read off the guess tape
  restricted to the union halo.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry

/-- A shrinking history has one layout bit per shrinking level. -/
private theorem ShrinkVertexHistory.length_layouts {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {B : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (h : ShrinkVertexHistory port suffix js A B), h.layouts.length = js.length
  | _, _, _, _, .nil _ => rfl
  | _ :: _, _, _, _, .cons _ rest => by simp [layouts, length_layouts rest]

namespace PlacementTable.NativeBlock

variable {K D : Type} [Fintype D] {T : BlockTables K D} (e : D ≃ Fin (Fintype.card D))
  (growth : ℕ)

/-- The first block of a decoded iteration tape is decoded from the first bits. -/
private theorem iterationBits_symm_fst {r k n Wd : ℕ}
    (t : BitString (guessBitCharge T growth r (k + 1) n Wd)) :
    ((iterationBits T e growth r (k + 1) n Wd).symm t).val.1 =
      ((blockBits T e growth (T.inputLanes r k) n Wd).symm fun i => t (Fin.castAdd _ i)).val :=
  rfl

/-- The remaining blocks of a decoded iteration tape are decoded from the remaining bits. -/
private theorem iterationBits_symm_snd {r k n Wd : ℕ}
    (t : BitString (guessBitCharge T growth r (k + 1) n Wd)) :
    ((iterationBits T e growth r (k + 1) n Wd).symm t).val.2 =
      ((iterationBits T e growth r k (T.nextBases n) (growth * (Wd + 1))).symm
        fun i => t (Fin.natAdd _ i)).val :=
  rfl

end PlacementTable.NativeBlock

namespace BlockTables

open PlacementTable.NativeBlock

section Words

variable {K D : Type} [Fintype D] (T : BlockTables K D) (growth : ℕ)

/-- **The words of a charged iteration tape.** A word of the first block (in the visit order of
`visitOrder`), or a word of the remaining blocks. -/
def IterationWord (r : ℕ) : ℕ → ℕ → Type
  | 0, _ => Empty
  | k + 1, n => Fin (headWords T (T.inputLanes r k) n) ⊕ IterationWord r k (T.nextBases n)

/-- **The bits of a word.** The positions, least significant bit first, of the bits of a word in
the charged guess tape of growth `growth` and initial word width `Wd`. -/
def wordBits {r : ℕ} : {k n : ℕ} → (Wd : ℕ) → T.IterationWord r k n →
    List (Fin (guessBitCharge T growth r k n Wd))
  | 0, _, _, q => (q : Empty).elim
  | k + 1, n, Wd, .inl i => List.ofFn fun j : Fin (stageBits growth Wd) =>
      Fin.castAdd (guessBitCharge T growth r k (T.nextBases n) (growth * (Wd + 1)))
        (finProdFinEquiv (m := headWords T (T.inputLanes r k) n) (i, j))
  | k + 1, n, Wd, .inr q => (wordBits (growth * (Wd + 1)) q).map
      (Fin.natAdd (headWords T (T.inputLanes r k) n * stageBits growth Wd))

end Words

variable {K D : Type} [Fintype D] {T : BlockTables K D} (e : D ≃ Fin (Fintype.card D))
  (growth : ℕ) {r : ℕ}

/-- **The value of a word** in an iteration tape. -/
def tapeWord : {k n : ℕ} → T.IterationTape r k n → T.IterationWord r k n → ℕ
  | 0, _, _, q => (q : Empty).elim
  | k + 1, n, t, .inl i => visitOrder T e (T.inputLanes r k) n t.1 i
  | _ + 1, _, t, .inr q => tapeWord t.2 q

private theorem tapeWord_inl {k n : ℕ} (t : T.IterationTape r (k + 1) n)
    (i : Fin (headWords T (T.inputLanes r k) n)) :
    tapeWord e t (.inl i : T.IterationWord r (k + 1) n) =
      visitOrder T e (T.inputLanes r k) n t.1 i := rfl

private theorem tapeWord_inr {k n : ℕ} (t : T.IterationTape r (k + 1) n)
    (q : T.IterationWord r k (T.nextBases n)) :
    tapeWord e t (.inr q : T.IterationWord r (k + 1) n) = tapeWord e t.2 q := rfl

/-- **The bits of a word give its decoded value.** Read least significant bit first, the bits
of a word in a charged guess tape are the number of that word in the decoded iteration tape. -/
private theorem lsbValue_wordBits : ∀ {k n : ℕ} (Wd : ℕ)
    (t : BitString (guessBitCharge T growth r k n Wd)) (q : T.IterationWord r k n),
    BitString.lsbValue ((T.wordBits growth Wd q).map t) =
      tapeWord e ((iterationBits T e growth r k n Wd).symm t).val q
  | 0, _, _, _, q => (q : Empty).elim
  | k + 1, n, Wd, t, .inl i => by
    rw [tapeWord_inl, iterationBits_symm_fst, visitOrder_blockBits_symm,
      ← BitString.lsbValue_ofFn]
    exact congrArg _ List.map_ofFn
  | _ + 1, _, Wd, t, .inr q => by
    rw [tapeWord_inr, iterationBits_symm_snd, ← lsbValue_wordBits _ _ q]
    exact congrArg _ (List.map_map ..)

namespace VertexIteration

/-- **The words read by the halo.** The words, block by block, that a selected iteration of this
placement history reads to produce the widths of the terminal arcs `W` and the local data at the
terminal positions `X`: the columns of the shrinking rows of the row halo and the raw refresh
indices of the read regions of every block. -/
def haloWords : {k n : ℕ} → {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r} → VertexIteration T r k L F →
    Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r) →
    Set (Fin (T.outputBases k n) × BitString r) → Set (T.IterationWord r k n)
  | _, _, _, _, .nil _, _, _ => ∅
  | _ + 1, _, _, _, .cons block rest, W, X =>
    (Sum.inl '' blockWords e block (rest.need W X) {y | rest.place y ∈ X} :
        Set (Fin _ ⊕ _)) ∪
      Sum.inr '' haloWords rest W X

/-- **The bits of a halo word are halo bits.** -/
private theorem mem_haloBits_of_mem_wordBits : ∀ {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F) (Wd : ℕ)
    (W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) {q : T.IterationWord r k n}
    (_ : q ∈ history.haloWords e W X) {p : Fin (guessBitCharge T growth r k n Wd)}
    (_ : p ∈ T.wordBits growth Wd q), p ∈ history.haloBits e growth Wd W X
  | _, _, _, _, .nil _, _, _, _, _, hq, _, _ => hq.elim
  | _ + 1, _, _, _, .cons block rest, Wd, W, X, _, hq, _, hp => by
    rcases hq with ⟨i, hi, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact Or.inl ⟨_, ⟨(i, j), ⟨hi, Set.mem_univ _⟩, rfl⟩, rfl⟩
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
      exact Or.inr ⟨p, mem_haloBits_of_mem_wordBits rest _ W X hq hp', rfl⟩

/-- **The layout bits have a fixed shape**: one bit per block and shrinking level. -/
theorem exists_ofFn_eq_layouts : ∀ {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F),
    ∃ f : Fin k → Fin T.degrees.length → Bool,
      (List.ofFn fun i => List.ofFn (f i)) = history.layouts
  | _, _, _, _, .nil _ => ⟨Fin.elim0, by simp [layouts]⟩
  | _, _, _, _, .cons block rest => by
    obtain ⟨f, hf⟩ := exists_ofFn_eq_layouts rest
    refine ⟨Fin.cons (fun j => block.layouts.getD j false) f, ?_⟩
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, layouts] at hf ⊢
    exact congrArg₂ _
      (List.ext_getElem (List.length_ofFn.trans block.shrinking.length_layouts.symm)
        fun _ _ h₂ => by simp [List.getElem?_eq_getElem h₂]) hf

end VertexIteration

/-! ### The union halo -/

/-- **The halo of some layout bits.** The halo guess bits of the terminal position `x` for a
placement history from the root level `L` with the layout bits `l`, or `∅` if there is no such
history. It extends `haloGuessBits` along the layout bits (`Function.extend`). Placement
histories from `L` are determined by their layout bits (`VertexIteration.eq_of_layouts`), so this
is the halo guess bits of the one history from `L` with the layout bits `l`. -/
noncomputable def haloOfLayouts {k n : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    List (List Bool) → Finset (Fin (guessBitCharge T growth r k n Wd)) :=
  Function.extend
    (fun p : (F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r) ×
      VertexIteration T r k L F => p.2.layouts)
    (fun p => p.2.haloGuessBits e growth Wd x) fun _ => ∅

/-- **The union halo of a terminal position.** The union, over every choice of one layout bit per
block and shrinking level, of the halo guess bits of the placement history from `L` with these
layout bits. It does not depend on the placement history. -/
noncomputable def unionHalo {k n : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    Finset (Fin (guessBitCharge T growth r k n Wd)) :=
  Finset.univ.biUnion fun f : Fin k → Fin T.degrees.length → Bool =>
    haloOfLayouts e growth L Wd x (List.ofFn fun i => List.ofFn (f i))

/-- The number of union halo bits of a terminal position. -/
noncomputable abbrev unionLength {k n : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) : ℕ :=
  (unionHalo e growth L Wd x).card

/-- **The union halo bits in increasing order.** A head reads the guess tape `t` of a terminal
position `x` through `t ∘ unionEmbedding`. -/
noncomputable def unionEmbedding {k n : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    Fin (unionLength e growth L Wd x) ↪o Fin (guessBitCharge T growth r k n Wd) :=
  (unionHalo e growth L Wd x).orderEmbOfFin rfl

/-- **The index of a guess bit in the union halo**: its rank among the union halo bits, and the
number of union halo bits for a bit outside the union halo. -/
noncomputable def unionIndex {k n : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r)
    (p : Fin (guessBitCharge T growth r k n Wd)) : ℕ :=
  if hp : p ∈ unionHalo e growth L Wd x then
    (((unionHalo e growth L Wd x).orderIsoOfFin rfl).symm ⟨p, hp⟩ : ℕ)
  else unionLength e growth L Wd x

/-- **The positions of a word** in the guess tape restricted to the union halo, least
significant bit first. They depend only on the root level, the initial word width, the terminal
position and the word. -/
noncomputable def wordPos {k n : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (q : T.IterationWord r k n) : List ℕ :=
  (T.wordBits growth Wd q).map (unionIndex e growth L Wd x)

/-- The index of a guess bit in the union halo is at most the number of union halo bits. -/
theorem unionIndex_le {k n : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r)
    (p : Fin (guessBitCharge T growth r k n Wd)) :
    unionIndex e growth L Wd x p ≤ unionLength e growth L Wd x := by
  unfold unionIndex
  split_ifs
  exacts [(Fin.isLt _).le, le_rfl]

/-- **Reading a union halo bit.** At the index of a union halo bit, the guess tape restricted to
the union halo holds that bit. -/
private theorem getD_unionIndex {k n : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r)
    (t : BitString (guessBitCharge T growth r k n Wd))
    {p : Fin (guessBitCharge T growth r k n Wd)} (hp : p ∈ unionHalo e growth L Wd x) :
    (List.ofFn (t ∘ unionEmbedding e growth L Wd x)).getD (unionIndex e growth L Wd x p) false =
      t p := by
  set s := unionHalo e growth L Wd x
  set j := (s.orderIsoOfFin rfl).symm ⟨p, hp⟩
  have hl : (j : ℕ) < (List.ofFn (t ∘ unionEmbedding e growth L Wd x)).length :=
    List.length_ofFn.symm ▸ j.isLt
  rw [unionIndex, dite_eq_left hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl,
    Option.getD_some, List.getElem_ofFn]
  exact congrArg t ((Finset.coe_orderIsoOfFin_apply s rfl j).symm.trans
    (congrArg Subtype.val (OrderIso.apply_symm_apply _ _)))

namespace VertexIteration

/-- The halo of the layout bits of a placement history is its halo. -/
private theorem haloOfLayouts_layouts {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F) (Wd : ℕ) (x : Fin (T.outputBases k n) × BitString r) :
    haloOfLayouts e growth L Wd x history.layouts = history.haloGuessBits e growth Wd x := by
  have hl : ∃ p : (F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r) ×
      VertexIteration T r k L F, p.2.layouts = history.layouts := ⟨⟨F, history⟩, rfl⟩
  classical
  rw [haloOfLayouts, Function.extend_def, dite_eq_left hl]
  exact haloGuessBits_eq_of_layouts e growth _ history hl.choose_spec Wd x

/-- **The bits of a halo word lie in the union halo.** -/
private theorem mem_unionHalo_of_mem_wordBits {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F) {Wd : ℕ} {x : Fin (T.outputBases k n) × BitString r}
    {q : T.IterationWord r k n} (hq : q ∈ history.haloWords e ∅ {x})
    {p : Fin (guessBitCharge T growth r k n Wd)} (hp : p ∈ T.wordBits growth Wd q) :
    p ∈ unionHalo e growth L Wd x := by
  obtain ⟨f, hf⟩ := history.exists_ofFn_eq_layouts
  refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, ?_⟩
  rw [hf, haloOfLayouts_layouts, mem_haloGuessBits]
  exact history.mem_haloBits_of_mem_wordBits e growth Wd ∅ {x} hq hp

/-- **A halo word is read off the union halo.** Let `q` be a word that the placement history
reads at the terminal position `x`. On the guess tape `t` restricted to the union halo, the bits
at the positions of `q`, least significant first, give the number of `q` in the iteration tape
decoded from `t`. -/
theorem lsbValue_wordPos_of_mem {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F) {Wd : ℕ} {x : Fin (T.outputBases k n) × BitString r}
    {q : T.IterationWord r k n} (hq : q ∈ history.haloWords e ∅ {x})
    (t : BitString (guessBitCharge T growth r k n Wd)) :
    BitString.lsbValue ((wordPos e growth L Wd x q).map
        ((List.ofFn (t ∘ unionEmbedding e growth L Wd x)).getD · false)) =
      tapeWord e ((iterationBits T e growth r k n Wd).symm t).val q := by
  rw [wordPos, List.map_map, ← lsbValue_wordBits]
  congr 1
  exact List.map_congr_left fun p hp =>
    getD_unionIndex e growth L Wd x t (history.mem_unionHalo_of_mem_wordBits e growth hq hp)

end VertexIteration

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
