/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipe

/-!
# Composing local recipes along appended prepared contractions

`PreparedContraction.append` composes a lower stage `a` with an upper stage `b`: the composite
hidden choice is the upper choice together with one lower choice per middle position, and the
lower stage at a middle position runs on the old assignment that the upper stage hands to it.

`LocalRecipe.compose` performs the same composition on recipes by substitution. The composite
hidden word is the upper hidden word followed by the lower hidden words, in the owner order of
the upper recipe. A lower hidden bit moves to its offset, and a lower received bit `j` becomes
bit `j` of the upper old output feeding that lower stage. A route lists the composite fields
(each an upper field or a lower field) and the composite old outputs (each a lower old output).

## Main definitions

* `PreparedContraction.ScalarBank.append`: the scalar bank of an appended contraction.
* `Recipe.Src.subst`, `Recipe.SelectorMap.subst`: substitution of sources.
* `Recipe.LocalRecipe.compose`: the composite recipe.
* `Recipe.Represents.append`: the composite recipe represents the appended contraction.

## Main results

* `PreparedContraction.claim_append`: the claim of an appended contraction is the upper claim
  plus the lower claims at all middle positions.
* `Recipe.LocalRecipe.compose_admit_iff`, `Recipe.LocalRecipe.count_compose_labels`: admission
  and label counts of a composite recipe, for any environments that agree with the substitution.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace PreparedContraction

open Finset

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
  {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}

/-- The scalar bank of an appended contraction: an upper map is numbered by the upper bank,
and a lower map at a middle position by the bank of that position. -/
def ScalarBank.append (earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v)
    (decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)) {v : U}
    (upper : b.ScalarBank v scalar)
    (lower : ∀ mid : {z // last z = v}, a.ScalarBank mid.val scalar) :
    (a.append b earlierKey decode).ScalarBank v scalar where
  number
    | .inl m => upper.number m
    | .inr ⟨mid, m⟩ => (lower mid).number m
  value_eq
    | .inl m => upper.value_eq m
    | .inr ⟨mid, m⟩ => (lower mid).value_eq m

/-- The claim of an appended contraction is the upper claim plus the lower claims of all middle
positions, each on the old assignment handed down by the upper stage. -/
theorem claim_append (earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v)
    (decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)) {v : U}
    (upper : b.ScalarBank v scalar)
    (lower : ∀ mid : {z // last z = v}, a.ScalarBank mid.val scalar)
    (z : (a.append b earlierKey decode).Hidden v) (bits : (e : H) → BitString (T.width e))
    (j : Fin k) :
    letI := Fintype.ofFinite {z // last z = v}
    (a.append b earlierKey decode).claim v (ScalarBank.append earlierKey decode upper lower) z bits
        j =
      b.claim v upper z.1 bits j + ∑ mid, a.claim mid.val (lower mid) (z.2 mid)
        (b.oldAssignment v z.1 bits mid) j := by
  let Mid := {z // last z = v}
  let : Fintype Mid := Fintype.ofFinite _
  let : Fintype (b.Map v) := @Fintype.ofFinite _ (b.mapFinite v)
  let (mid : Mid) : Fintype (a.Map mid.val) := @Fintype.ofFinite _ (a.mapFinite mid.val)
  let : Fintype ((a.append b earlierKey decode).Map v) :=
    @Fintype.ofFinite _ ((a.append b earlierKey decode).mapFinite v)
  let e : (a.append b earlierKey decode).Map v ≃ (b.Map v ⊕ ((mid : Mid) × a.Map mid.val)) :=
    Equiv.refl _
  unfold claim
  refine (Fintype.sum_equiv e _ (fun m => (a.append b earlierKey decode).occurrenceCount v
    (ScalarBank.append earlierKey decode upper lower) z bits (e.symm m) j) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

end PreparedContraction

namespace Recipe

section Lists

private theorem getD_map {α β : Type} (l : List α) (d : α) (f : α → β) (n : ℕ) :
    (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

private theorem getD_of_lt {α : Type} (l : List α) (d : α) {n : ℕ} (h : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

end Lists

/-- Substitute a source of one stage by a source of the composite. Hidden bit `i` below
`hidden` moves to `offset + i`, a hidden bit past `hidden` reads `false` (as it does in the
stage's own word), and received bit `i` becomes `received i`. -/
def Src.subst (hidden offset : ℕ) (received : ℕ → Src) : Src → Src
  | .hid i => if i < hidden then .hid (offset + i) else .const false
  | .recv i => received i
  | .const b => .const b

/-- A substituted source reads in the composite environment what the source reads in the
stage's own environment, when the moved hidden bits and the received sources agree. -/
theorem Src.read_subst {env env' : Env} {hidden offset : ℕ} {received : ℕ → Src}
    (hid : ∀ i < hidden, env.1.getD (offset + i) false = env'.1.getD i false)
    (len : env'.1.length ≤ hidden)
    (recv : ∀ i, (received i).read env = env'.2.getD i false) (s : Src) :
    (s.subst hidden offset received).read env = s.read env' := by
  cases s with
  | hid i =>
    by_cases hi : i < hidden
    · simp only [subst, ite_eq_left hi, read]
      exact hid i hi
    · simp only [subst, ite_eq_right hi, read]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  | recv i => exact recv i
  | const b => rfl

/-- Reading substituted sources equals reading the original sources elsewhere. -/
theorem Src.readAll_map {env env' : Env} {f : Src → Src}
    (hf : ∀ s, (f s).read env = s.read env') (l : List Src) :
    Src.readAll env (l.map f) = Src.readAll env' l := by
  simp [readAll, Function.comp_def, hf]

/-- Bit `i` of a read list is the read of source `i` (`false` past the end). -/
theorem Src.getD_readAll (env : Env) (l : List Src) (i : ℕ) :
    (Src.readAll env l).getD i false = (l.getD i (.const false)).read env := by
  exact getD_map l (.const false) (Src.read env) i

/-- Substitute the sources of a selector map. -/
def SelectorMap.subst (d : SelectorMap) (f : Src → Src) : SelectorMap :=
  { d with supply := d.supply.map (·.map f), demand := d.demand.map (·.map f) }

namespace SelectorMap

variable (d : SelectorMap) {f : Src → Src} {env env' : Env}

theorem supplyBits_subst (hf : ∀ s, (f s).read env = s.read env') :
    (d.subst f).supplyBits env = d.supplyBits env' := by
  simp only [subst, supplyBits, List.map_map]
  exact List.map_congr_left fun l _ => Src.readAll_map hf l

theorem admit_subst (hf : ∀ s, (f s).read env = s.read env') :
    (d.subst f).admit env = d.admit env' := by
  unfold admit selectorNumbers anchorHeader
  rw [d.supplyBits_subst hf]
  rfl

theorem labels_subst (hf : ∀ s, (f s).read env = s.read env') :
    (d.subst f).labels env = d.labels env' := by
  have hd (i : ℕ) : Src.readAll env ((d.subst f).demand.getD i []) =
      Src.readAll env' (d.demand.getD i []) := by
    rw [← Src.readAll_map hf]
    exact congrArg (Src.readAll env) (getD_map d.demand [] (·.map f) i)
  have hlen : (d.subst f).supply.length = d.supply.length := List.length_map ..
  unfold labels key slice selectorNumbers anchorHeader
  rw [d.supplyBits_subst hf, hlen]
  simp only [hd]
  rfl

end SelectorMap

namespace LocalRecipe

/-- The recipe with no hidden bits, fields, maps or owners. -/
def empty : LocalRecipe :=
  ⟨0, [], [], []⟩

/-- The lower recipe at owner `i` of the upper recipe (`empty` past the end of the list). -/
def lowerAt (Ra : List LocalRecipe) (i : ℕ) : LocalRecipe :=
  Ra.getD i empty

/-- The offset of the hidden word of lower stage `i` in the composite hidden word. -/
def lowerOffset (Rb : LocalRecipe) (Ra : List LocalRecipe) (i : ℕ) : ℕ :=
  Rb.hidden + ((List.range i).map fun l => (lowerAt Ra l).hidden).sum

/-- An upper source in the composite: the upper hidden word is the prefix. -/
def upperSubst (Rb : LocalRecipe) : Src → Src :=
  Src.subst Rb.hidden 0 .recv

/-- A source of lower stage `i` in the composite: hidden bits move to the stage's offset, and
received bit `j` is bit `j` of the upper old output `i`. -/
def lowerSubst (Rb : LocalRecipe) (Ra : List LocalRecipe) (i : ℕ) : Src → Src :=
  Src.subst (lowerAt Ra i).hidden (lowerOffset Rb Ra i) fun j =>
    Rb.upperSubst ((Rb.oldOut.getD i []).getD j (.const false))

/-- Where the composite fields and old outputs come from: field `.inl p` is upper field `p`,
field `.inr (i, q)` is field `q` of lower stage `i`, and old output `(i, q)` is old output `q`
of lower stage `i`. -/
structure Route where
  /-- The source of each composite field. -/
  fields : List (ℕ ⊕ ℕ × ℕ)
  /-- The source of each composite old output. -/
  old : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- One composite field, read from its routed stage. -/
def routeField (Rb : LocalRecipe) (Ra : List LocalRecipe) : ℕ ⊕ ℕ × ℕ → List Src
  | .inl p => (Rb.fields.getD p []).map Rb.upperSubst
  | .inr (i, q) => ((lowerAt Ra i).fields.getD q []).map (lowerSubst Rb Ra i)

/-- One composite old output, read from its routed lower stage. -/
def routeOld (Rb : LocalRecipe) (Ra : List LocalRecipe) (r : ℕ × ℕ) : List Src :=
  ((lowerAt Ra r.1).oldOut.getD r.2 []).map (lowerSubst Rb Ra r.1)

/-- Compose an upper recipe with the lower recipes of its owners (lower recipe `i` receives the
upper old output `i`). The maps are the upper maps followed by the maps of each lower stage. -/
def compose (Rb : LocalRecipe) (Ra : List LocalRecipe) (route : Route) : LocalRecipe where
  hidden := lowerOffset Rb Ra Rb.oldOut.length
  fields := route.fields.map (routeField Rb Ra)
  maps := Rb.maps.map (·.subst Rb.upperSubst) ++
    (List.range Rb.oldOut.length).flatMap fun i =>
      (lowerAt Ra i).maps.map (·.subst (lowerSubst Rb Ra i))
  oldOut := route.old.map (routeOld Rb Ra)

variable {Rb : LocalRecipe} {Ra : List LocalRecipe} {route : Route} {envC envB : Env}
  {envs : ℕ → Env}

/-- A composite recipe admits exactly when the upper recipe and every lower recipe admit, on
environments that agree with the substitutions. -/
theorem compose_admit_iff (upper : ∀ s, (Rb.upperSubst s).read envC = s.read envB)
    (lower : ∀ i < Rb.oldOut.length, ∀ s, (lowerSubst Rb Ra i s).read envC = s.read (envs i)) :
    (Rb.compose Ra route).admit envC = true ↔
      Rb.admit envB = true ∧ ∀ i < Rb.oldOut.length, (lowerAt Ra i).admit (envs i) = true := by
  simp only [LocalRecipe.admit, compose, List.all_append, List.all_map, List.all_flatMap,
    Bool.and_eq_true, List.all_eq_true, List.mem_range, Function.comp_apply]
  refine and_congr (forall₂_congr fun d _ => by rw [d.admit_subst upper]) ?_
  refine forall_congr' fun i => ⟨fun h hi d hd => ?_, fun h hi d hd => ?_⟩
  · rw [← d.admit_subst (lower i hi)]
    exact h hi d hd
  · rw [d.admit_subst (lower i hi)]
    exact h hi d hd

/-- The labels of a composite recipe count as the upper labels plus the labels of every lower
stage, on environments that agree with the substitutions. -/
theorem count_compose_labels (upper : ∀ s, (Rb.upperSubst s).read envC = s.read envB)
    (lower : ∀ i < Rb.oldOut.length, ∀ s, (lowerSubst Rb Ra i s).read envC = s.read (envs i))
    (j : ℕ) :
    ((Rb.compose Ra route).labels envC).count j = (Rb.labels envB).count j +
      ((List.range Rb.oldOut.length).map fun i =>
        ((lowerAt Ra i).labels (envs i)).count j).sum := by
  simp only [LocalRecipe.labels, compose, List.flatMap_append, List.count_append,
    List.flatMap_map, List.flatMap_assoc]
  congr 1
  · exact congrArg (fun l => l.count j)
      (congrArg (Rb.maps.flatMap ·) (funext fun d => d.labels_subst upper))
  · rw [List.count_flatMap]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    exact congrArg (fun l => l.count j) (congrArg ((lowerAt Ra i).maps.flatMap ·)
      (funext fun d => d.labels_subst (lower i hi)))

/-- The hidden width of a composite recipe is the upper width plus all lower widths. -/
theorem lowerOffset_eq_sum (Rb : LocalRecipe) (Ra : List LocalRecipe) (i : ℕ) :
    lowerOffset Rb Ra i = Rb.hidden + ∑ l : Fin i, (lowerAt Ra l).hidden := by
  rw [lowerOffset, sum_map_range]

end LocalRecipe

section Words

open SixPartyLayout

/-- Concatenate a word with an ordered family of words. -/
def joinWords (h : ℕ) {n : ℕ} (w : Fin n → ℕ) {total : ℕ} (eq : h + ∑ i, w i = total) :
    BitString h × ((i : Fin n) → BitString (w i)) ≃ BitString total :=
  ((Equiv.refl _).prodCongr (sliceFields w).symm).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr eq)) (Equiv.refl Bool)))

variable {h n total : ℕ} {w : Fin n → ℕ} (eq : h + ∑ i, w i = total) (x : BitString h)
  (y : (i : Fin n) → BitString (w i))

/-- The first word is the prefix of a joined word. -/
theorem getD_joinWords_left (j : ℕ) (hj : j < h) :
    (List.ofFn (joinWords h w eq (x, y))).getD j false = (List.ofFn x).getD j false := by
  have hk : j < total := by omega
  rw [getD_of_lt _ _ (by simpa using hk), getD_of_lt _ _ (by simpa using hj),
    List.getElem_ofFn, List.getElem_ofFn]
  have hidx : (finSumFinEquiv.trans (finCongr eq)).symm ⟨j, hk⟩ = Sum.inl ⟨j, hj⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    simp
  change (Equiv.sumArrowEquivProdArrow _ _ _).symm (x, (sliceFields w).symm y)
    ((finSumFinEquiv.trans (finCongr eq)).symm ⟨j, hk⟩) = x ⟨j, hj⟩
  rw [hidx]
  rfl

/-- Word `i` of the family starts after the first word and the earlier words of the family. -/
theorem getD_joinWords_right (i : Fin n) (off : ℕ)
    (hoff : off = h + ∑ l : Fin i, w (Fin.castLE i.isLt.le l)) (j : ℕ) (hj : j < w i) :
    (List.ofFn (joinWords h w eq (x, y))).getD (off + j) false =
      (List.ofFn (y i)).getD j false := by
  have hp : (finSigmaFinEquiv (n := w) ⟨i, ⟨j, hj⟩⟩ : ℕ) =
      ∑ l : Fin i, w (Fin.castLE i.isLt.le l) + j := finSigmaFinEquiv_apply _
  have hk : off + j < total := by
    have := (finSigmaFinEquiv (n := w) ⟨i, ⟨j, hj⟩⟩).isLt
    omega
  rw [getD_of_lt _ _ (by simpa using hk), getD_of_lt _ _ (by simpa using hj),
    List.getElem_ofFn, List.getElem_ofFn]
  have hidx : (finSumFinEquiv.trans (finCongr eq)).symm ⟨off + j, hk⟩ =
      Sum.inr (finSigmaFinEquiv (n := w) ⟨i, ⟨j, hj⟩⟩) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd, hp, hoff]
    omega
  change (Equiv.sumArrowEquivProdArrow _ _ _).symm (x, (sliceFields w).symm y)
    ((finSumFinEquiv.trans (finCongr eq)).symm ⟨off + j, hk⟩) = y i ⟨j, hj⟩
  rw [hidx]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inr, sliceFields, Equiv.coe_fn_symm_mk]
  rw [Equiv.symm_apply_apply]

end Words

section Append

open PreparedContraction LocalRecipe

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
  {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
  {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
  {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)}
  {v : U} {Rb : LocalRecipe} {Ra : List LocalRecipe}
  {upperBank : b.ScalarBank v scalar}
  {lowerBank : ∀ mid : {z // last z = v}, a.ScalarBank mid.val scalar}
  {recOf : ((e : H) → BitString (T.width e)) → List Bool}
  {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
  {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N.width e)) → List Bool}
  {orderB : B v ≃ Fin Rb.fields.length} {ownersB : {z // last z = v} ≃ Fin Rb.oldOut.length}
  {orderA : ∀ mid : {z // last z = v}, A mid.val ≃ Fin (lowerAt Ra (ownersB mid)).fields.length}
  {ownersA : ∀ mid : {z // last z = v},
    {u : V // first u = mid.val} ≃ Fin (lowerAt Ra (ownersB mid)).oldOut.length}
  (rb : Represents Rb b v upperBank recOf lowerB orderB ownersB)
  (ra : ∀ mid, Represents (lowerAt Ra (ownersB mid)) a mid.val (lowerBank mid) (lowerB mid)
    (lowerA mid) (orderA mid) (ownersA mid))

/-- The composite hidden word: the upper word followed by the lower words in owner order. -/
def Represents.appendWord :
    (a.append b earlierKey decode).Hidden v ≃ BitString (lowerOffset Rb Ra Rb.oldOut.length) :=
  (rb.word.prodCongr ((Equiv.piCongrRight fun mid => (ra mid).word).trans
    (Equiv.piCongrLeft (fun i : Fin Rb.oldOut.length => BitString (lowerAt Ra i).hidden)
      ownersB))).trans
      (joinWords Rb.hidden (fun i => (lowerAt Ra i).hidden)
        (lowerOffset_eq_sum Rb Ra Rb.oldOut.length).symm)

/-- An upper source reads in the composite environment what it reads at the upper stage. -/
theorem Represents.read_upperSubst (z : (a.append b earlierKey decode).Hidden v)
    (bits : (e : H) → BitString (T.width e)) (s : Src) :
    (Rb.upperSubst s).read (List.ofFn (rb.appendWord ra z), recOf bits) =
      s.read (List.ofFn (rb.word z.1), recOf bits) := by
  refine Src.read_subst (fun i hi => ?_) (by simp) (fun _ => rfl) s
  rw [zero_add]
  exact getD_joinWords_left _ _ _ i hi

/-- A source of the lower stage at `mid` reads in the composite environment what it reads at
that lower stage, on the bits handed down by the upper stage. -/
theorem Represents.read_lowerSubst (z : (a.append b earlierKey decode).Hidden v)
    (bits : (e : H) → BitString (T.width e)) (mid : {z // last z = v}) (i : ℕ)
    (hi : (ownersB mid : ℕ) = i) (s : Src) :
    (lowerSubst Rb Ra i s).read (List.ofFn (rb.appendWord ra z), recOf bits) =
      s.read (List.ofFn ((ra mid).word (z.2 mid)),
        lowerB mid (b.oldAssignment v z.1 bits mid)) := by
  subst hi
  refine Src.read_subst (fun j hj => ?_) (by simp) (fun j => ?_) s
  · have := getD_joinWords_right (lowerOffset_eq_sum Rb Ra Rb.oldOut.length).symm (rb.word z.1)
      (Equiv.piCongrLeft (fun i : Fin Rb.oldOut.length => BitString (lowerAt Ra i).hidden) ownersB
        (fun mid => (ra mid).word (z.2 mid))) (ownersB mid) _ (lowerOffset_eq_sum ..) j hj
    rw [Equiv.piCongrLeft_apply_apply] at this
    exact this
  · rw [rb.read_upperSubst ra, ← Src.getD_readAll, rb.old z.1 bits mid,
      getD_of_lt _ _ (ownersB mid).isLt]
    rfl

/-- Admission and label counts of the composite recipe at a composite hidden choice. -/
theorem Represents.append_admit_count {route : Route}
    (z : (a.append b earlierKey decode).Hidden v) (bits : (e : H) → BitString (T.width e)) :
    ((Rb.compose Ra route).admit (List.ofFn (rb.appendWord ra z), recOf bits) = true ↔
      ∀ m, ((a.append b earlierKey decode).selectParameters v z bits m).isSome) ∧
    ((Rb.compose Ra route).admit (List.ofFn (rb.appendWord ra z), recOf bits) = true →
      ∀ j : Fin k,
        ((Rb.compose Ra route).labels (List.ofFn (rb.appendWord ra z), recOf bits)).count j.val =
          (a.append b earlierKey decode).claim v
            (ScalarBank.append earlierKey decode upperBank lowerBank) z bits j) := by
  let envOf (mid : {z // last z = v}) : Env :=
    (List.ofFn ((ra mid).word (z.2 mid)), lowerB mid (b.oldAssignment v z.1 bits mid))
  let envs (i : ℕ) : Env :=
    if hi : i < Rb.oldOut.length then envOf (ownersB.symm ⟨i, hi⟩) else ([], [])
  have henvs (mid : {z // last z = v}) : envs (ownersB mid) = envOf mid := by
    simp [envs]
  have lower : ∀ i < Rb.oldOut.length, ∀ s, (lowerSubst Rb Ra i s).read
      (List.ofFn (rb.appendWord ra z), recOf bits) = s.read (envs i) := by
    intro i hi s
    simp only [envs, hi, ↓reduceDIte]
    exact rb.read_lowerSubst ra z bits _ i (by simp) s
  have hadmit := compose_admit_iff (route := route) (rb.read_upperSubst ra z bits) lower
  refine ⟨?_, fun admit j => ?_⟩
  · rw [hadmit, rb.admit z.1 bits]
    constructor
    · rintro ⟨hb, ha⟩ (m | ⟨mid, m⟩)
      · exact hb m
      · have := ha _ (ownersB mid).isLt
        rw [henvs] at this
        exact ((ra mid).admit _ _).1 this m
    · intro h
      refine ⟨fun m => h (.inl m), fun i hi => ?_⟩
      obtain ⟨mid, hmid⟩ := ownersB.surjective ⟨i, hi⟩
      obtain rfl : (ownersB mid : ℕ) = i := by rw [hmid]
      rw [henvs]
      exact ((ra mid).admit _ _).2 fun m => h (.inr ⟨mid, m⟩)
  · obtain ⟨hb, ha⟩ := hadmit.1 admit
    rw [count_compose_labels (route := route) (rb.read_upperSubst ra z bits) lower, claim_append,
      rb.count z.1 bits hb j, sum_map_range]
    congr 1
    let : Fintype {z // last z = v} := Fintype.ofFinite _
    rw [← ownersB.sum_comp]
    refine Finset.sum_congr rfl fun mid _ => ?_
    have hadm := ha _ (ownersB mid).isLt
    rw [henvs] at hadm ⊢
    exact (ra mid).count _ _ hadm j

/-- Each composite field reads the prepared word of its key: the upper field for a key
introduced by the upper stage, and the routed lower field for a key recovered from a middle
position. -/
theorem Represents.append_field {route : Route}
    {orderC : B v ≃ Fin (Rb.compose Ra route).fields.length}
    (fresh : ∀ key, decode v key = none →
      route.fields[(orderC key : ℕ)]? = some (.inl (orderB key)))
    (inherited : ∀ key mid lk, decode v key = some ⟨mid, lk⟩ →
      route.fields[(orderC key : ℕ)]? = some (.inr ((ownersB mid : ℕ), (orderA mid lk : ℕ))))
    (z : (a.append b earlierKey decode).Hidden v) (bits : (e : H) → BitString (T.width e))
    (key : B v) :
    List.ofFn ((a.append b earlierKey decode).sourceWord v z bits key).2 =
      Src.readAll (List.ofFn (rb.appendWord ra z), recOf bits)
        (Rb.compose Ra route).fields[orderC key] := by
  have hget (r : ℕ ⊕ ℕ × ℕ) (hr : route.fields[(orderC key : ℕ)]? = some r) :
      (Rb.compose Ra route).fields[orderC key] = routeField Rb Ra r := by
    have h : (Rb.compose Ra route).fields[(orderC key : ℕ)]? = some (routeField Rb Ra r) := by
      change (route.fields.map (routeField Rb Ra))[(orderC key : ℕ)]? = _
      rw [List.getElem?_map, hr]
      rfl
    rw [List.getElem?_eq_getElem (orderC key).isLt] at h
    exact Option.some.inj h
  cases hd : decode v key with
  | none =>
    have hw : (a.append b earlierKey decode).sourceWord v z bits key =
        b.sourceWord v z.1 bits key := by
      simp only [sourceWord, PreparedContraction.append, hd]
    rw [hget _ (fresh key hd), hw, rb.field z.1 bits key, routeField,
      Src.readAll_map (rb.read_upperSubst ra z bits), getD_of_lt _ _ (orderB key).isLt]
    rfl
  | some p =>
    obtain ⟨mid, lk⟩ := p
    have hw : (a.append b earlierKey decode).sourceWord v z bits key =
        a.sourceWord mid.val (z.2 mid) (b.oldAssignment v z.1 bits mid) lk := by
      simp only [sourceWord, PreparedContraction.append, hd]
    rw [hget _ (inherited key mid lk hd), hw, (ra mid).field _ _ lk, routeField,
      Src.readAll_map (rb.read_lowerSubst ra z bits mid _ rfl),
      getD_of_lt _ _ (orderA mid lk).isLt]
    rfl

/-- Each composite owner reads its received bits, on its old assignment, from its routed lower
old output. -/
theorem Represents.append_old {route : Route}
    {ownersC : {u : V // (last ∘ first) u = v} ≃ Fin (Rb.compose Ra route).oldOut.length}
    (owners : ∀ u, route.old[(ownersC u : ℕ)]? =
      some ((ownersB (composeFiber first last v u).1 : ℕ),
        (ownersA _ (composeFiber first last v u).2 : ℕ)))
    (z : (a.append b earlierKey decode).Hidden v) (bits : (e : H) → BitString (T.width e))
    (u : {u : V // (last ∘ first) u = v}) :
    lowerA (composeFiber first last v u).1 (composeFiber first last v u).2
        ((a.append b earlierKey decode).oldAssignment v z bits u) =
      Src.readAll (List.ofFn (rb.appendWord ra z), recOf bits)
        (Rb.compose Ra route).oldOut[ownersC u] := by
  let x := composeFiber first last v u
  have hget : (Rb.compose Ra route).oldOut[ownersC u] =
      routeOld Rb Ra ((ownersB x.1 : ℕ), (ownersA _ x.2 : ℕ)) := by
    have h : (Rb.compose Ra route).oldOut[(ownersC u : ℕ)]? =
        some (routeOld Rb Ra ((ownersB x.1 : ℕ), (ownersA _ x.2 : ℕ))) := by
      change (route.old.map (routeOld Rb Ra))[(ownersC u : ℕ)]? = _
      rw [List.getElem?_map, owners u]
      rfl
    rw [List.getElem?_eq_getElem (ownersC u).isLt] at h
    exact Option.some.inj h
  rw [hget, routeOld, Src.readAll_map (rb.read_lowerSubst ra z bits x.1 _ rfl),
    getD_of_lt _ _ (ownersA _ x.2).isLt]
  exact (ra x.1).old (z.2 x.1) (b.oldAssignment v z.1 bits x.1) x.2

/-- **Recipes compose along appended contractions.** If `Rb` represents the upper stage `b` at
`v` and, for every middle position `mid`, the lower recipe at its owner number represents the
lower stage `a` at `mid` (receiving the bits that `Rb` hands to `mid`), then the composite recipe
represents `a.append b earlierKey decode` at `v`.

The route must list, at the composite number of each key, the upper field of a key that the
upper stage introduces and the lower field of a key recovered from a middle position; and at the
composite number of each original owner, the old output of that owner in its middle stage. -/
def Represents.append {route : Route}
    {orderC : B v ≃ Fin (Rb.compose Ra route).fields.length}
    {ownersC : {u : V // (last ∘ first) u = v} ≃ Fin (Rb.compose Ra route).oldOut.length}
    (fresh : ∀ key, decode v key = none →
      route.fields[(orderC key : ℕ)]? = some (.inl (orderB key)))
    (inherited : ∀ key mid lk, decode v key = some ⟨mid, lk⟩ →
      route.fields[(orderC key : ℕ)]? = some (.inr ((ownersB mid : ℕ), (orderA mid lk : ℕ))))
    (owners : ∀ u, route.old[(ownersC u : ℕ)]? =
      some ((ownersB (composeFiber first last v u).1 : ℕ),
        (ownersA _ (composeFiber first last v u).2 : ℕ))) :
    Represents (Rb.compose Ra route) (a.append b earlierKey decode) v
      (ScalarBank.append earlierKey decode upperBank lowerBank) recOf
      (fun u => lowerA (composeFiber first last v u).1 (composeFiber first last v u).2)
      orderC ownersC where
  word := rb.appendWord ra
  field := rb.append_field ra fresh inherited
  «admit» z bits := (rb.append_admit_count ra z bits).1
  count z bits := (rb.append_admit_count ra z bits).2
  old := rb.append_old ra owners

end Append

end Recipe

end Cslib.Circuits.Frontier.ShrinkPacking
