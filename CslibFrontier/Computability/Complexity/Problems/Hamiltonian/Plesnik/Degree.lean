/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Graph
import CslibFrontier.Foundations.Data.List.NodupFlatMap
import CslibFrontier.Foundations.Data.List.Perm

/-!
# Occurrence degrees in Plesník's directed construction

Every declared vertex has one incoming and two outgoing arc occurrences, or two
incoming and one outgoing. The invariant follows the two available slots per
vertex and counts each enabled arc separately. In particular it supplies the
unique-incidence hypothesis used when drawing the Hamiltonian vertex split.

Adapted from Luka Uljaj's rolling-die-np [Uljaj2026RollingDie] at
`e66bec0db4b21567cfb6b5411a1b718ccc0cec54`,
[the degree proof](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/DiceReduction/PlesnikDegree.lean).
-/

public section

namespace Cslib.Complexity.Plesnik.Degree

open SlotGraph Station

variable {T V W I : Type} {m n r k : ℕ}

-- Use the same Boolean equality for the abstract vertex type and the sum types of the patches.
attribute [local instance 2000] instBEqOfDecidableEq

/-! ### Counting the enabled slots of a graph -/

private def slots (g : SlotGraph V) (u : V) : List Bool :=
  [false, true].filter (g.enabled u)

private def tags (g : SlotGraph V) (vs : List V) : List (Tag V) :=
  vs.flatMap fun u => (slots g u).map (u, ·)

private def head (g : SlotGraph V) (t : Tag V) := g.dest t.1 t.2
private def targets (g : SlotGraph V) (vs : List V) := (tags g vs).map (head g)

private def quota (g : SlotGraph V) (u : V) := if g.enabled u true then 1 else 2

private def unitCount [DecidableEq V] (a v : V) : Nat := if a = v then 1 else 0

/-- Count actual named arcs, including both incidences of parallel slots.
    Every vertex must have degree pair (1,2) or (2,1). -/
private structure Cubic [DecidableEq V] (g : SlotGraph V) (vs : List V) : Prop where
  unique : vs.Nodup
  cover : ∀ v, v ∈ vs
  basic : ∀ v, g.enabled v false = true
  balance : ∀ v, List.count v (targets g vs) = quota g v

private theorem tags_mem (g : SlotGraph V) (vs : List V) (t : Tag V) :
    t ∈ tags g vs ↔ t.1 ∈ vs ∧ g.enabled t.1 t.2 = true := by
  obtain ⟨v, s⟩ := t
  cases s <;> simp [tags, slots]

private theorem tags_nodup (g : SlotGraph V) (vs : List V) (nd : vs.Nodup) : (tags g vs).Nodup := by
  exact List.nodup_flatMap_map nd
    (fun u => (by decide : [false, true].Nodup).filter (g.enabled u))
    (fun _ _ _ _ eq => Prod.mk.inj eq)

private theorem count_one [DecidableEq V] (a v : V) (xs : List V) :
    List.count v (a :: xs) = List.count v xs + unitCount a v := by simp [List.count_cons, unitCount]

private theorem redirect_count [DecidableEq T] [DecidableEq V] (ts : List T) (nd : ts.Nodup)
    (a : T) (ha : a ∈ ts) (f : T → V) (dest v : V) :
    List.count v (ts.map (fun t => if t = a then dest else f t)) + unitCount (f a) v =
      List.count v (ts.map f) + unitCount dest v := by
  obtain ⟨pre, post, eq⟩ := List.append_of_mem ha
  let rem := pre ++ post
  have perm : ts.Perm (a :: rem) := eq ▸ List.perm_middle
  have fresh := (List.nodup_cons.mp (perm.nodup_iff.mp nd)).1
  rw [(perm.map _).count_eq v, (perm.map f).count_eq v]
  simp only [List.map_cons, count_one]
  have same : rem.map (fun t => if t = a then dest else f t) = rem.map f := by
    apply List.map_congr_left
    intro t ht
    have ne : t ≠ a := fun h => fresh (h ▸ ht)
    simp [ne]
  rw [same]
  simp
  omega

private theorem redirect_two [DecidableEq T] [DecidableEq V] (ts : List T) (nd : ts.Nodup)
    (a b : T) (ha : a ∈ ts) (hb : b ∈ ts) (diff : a ≠ b) (f : T → V) (da db v : V) :
    List.count v (ts.map (fun t => if t = a then da else if t = b then db else f t)) +
        unitCount (f a) v + unitCount (f b) v =
      List.count v (ts.map f) + unitCount da v + unitCount db v := by
  have first := redirect_count ts nd b hb f db v
  have last := redirect_count ts nd a ha (fun t => if t = b then db else f t) da v
  simp only [ite_eq_right diff] at last
  omega

private theorem count_inl [DecidableEq V] [DecidableEq W] (xs : List V) (v : V) :
    List.count (.inl v) (xs.map (Sum.inl (β := W))) = List.count v xs :=
  List.count_map_of_injective xs _ Sum.inl_injective v

private theorem count_inr [DecidableEq V] [DecidableEq W] (xs : List W) (v : W) :
    List.count (.inr v) (xs.map (Sum.inr (α := V))) = List.count v xs :=
  List.count_map_of_injective xs _ Sum.inr_injective v

private theorem count_other_left [DecidableEq V] [DecidableEq W] (xs : List V) (v : W) :
    List.count (.inr v) (xs.map (Sum.inl (β := W))) = 0 := by
  apply List.count_eq_zero_of_not_mem
  simp

private theorem count_other_right [DecidableEq V] [DecidableEq W] (xs : List W) (v : V) :
    List.count (.inl v) (xs.map (Sum.inr (α := V))) = 0 := by
  apply List.count_eq_zero_of_not_mem
  simp

private def joinList (xs : List V) (ys : List W) : List (Sum V W) :=
  xs.map Sum.inl ++ ys.map Sum.inr

private theorem join_all (xs : List V) (ys : List W) (x : ∀ v, v ∈ xs) (y : ∀ w, w ∈ ys) :
    ∀ z, z ∈ joinList xs ys := by rintro (v|w) <;> simp [joinList, x, y]

private theorem map_targets {g : SlotGraph V} {h : SlotGraph W} (xs : List V) (f : V → W)
    (en : ∀ u s, h.enabled (f u) s = g.enabled u s) (destination : Tag V → W)
    (dest : ∀ u s, g.enabled u s = true → h.dest (f u) s = destination (u, s)) :
    targets h (xs.map f) = (tags g xs).map destination := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    have next : slots h (f u) = slots g u := by rw [slots, slots, funext (en u)]
    have read : (slots g u).map (fun s => h.dest (f u) s) =
        (slots g u).map (fun s => destination (u, s)) := by
      apply List.map_congr_left
      intro s hs
      exact dest _ _ (List.mem_filter.mp hs).2
    have rem := ih
    unfold targets tags at rem ⊢
    simp only [List.map_cons, List.flatMap_cons, List.map_append, rem, List.map_map,
      Function.comp_def, head, next, read]

private theorem append_targets (g : SlotGraph V) (xs ys : List V) :
    targets g (xs ++ ys) = targets g xs ++ targets g ys := by
  simp [targets, tags, List.flatMap_append]

/-! ### Installing an XOR patch -/

private def insideEnds : List (Fin 8) := [4, 0, 2, 6, 2, 5, 1, 5, 7, 3]

private theorem xor_internal [DecidableEq V] (g : SlotGraph V) (a b : Tag V) (z : Sum V (Fin 8)) :
    List.count z (targets (g.xor a b) ((List.finRange 8).map Sum.inr)) =
      unitCount (.inl (head g a)) z + unitCount (.inl (head g b)) z +
        List.count z (insideEnds.map Sum.inr) := by
  change List.count z [.inr 4, .inr 0, .inr 2, .inr 6, .inr 2, .inl (head g a),
    .inr 5, .inl (head g b), .inr 1, .inr 5, .inr 7, .inr 3] = _
  simp only [insideEnds, List.map_cons, List.map_nil, count_one, List.count_nil]
  omega

private theorem xor_cubic [DecidableEq V] (g : SlotGraph V) (vs : List V) (old : Cubic g vs)
    (a b : Tag V) (different : a ≠ b) (liveA : g.enabled a.1 a.2 = true)
    (liveB : g.enabled b.1 b.2 = true) :
    Cubic (g.xor a b) (joinList vs (List.finRange 8)) := by
  let ts := tags g vs
  let orig := fun t : Tag V => Sum.inl (β := Fin 8) (head g t)
  let changed := fun t : Tag V =>
    if t = a then .inr (0 : Fin 8) else if t = b then .inr 7 else orig t
  have external : targets (g.xor a b) (vs.map Sum.inl) = ts.map changed := by
    apply map_targets vs Sum.inl (fun _ _ => rfl)
    intro u s _
    change (match g.encode a b u s with
      | .inl w => Sum.inl (β := Fin 8) w
      | .inr side => Sum.inr (if side then 0 else 7)) = _
    simp only [encode, changed, orig, head]
    by_cases first : (u, s) = a <;> by_cases second : (u, s) = b <;>
      simp [first, second, Ne.symm different]
  have ha := (tags_mem g vs a).mpr ⟨old.cover _, liveA⟩
  have hb := (tags_mem g vs b).mpr ⟨old.cover _, liveB⟩
  have total (z : Sum V (Fin 8)) :
      List.count z (targets (g.xor a b) (joinList vs (List.finRange 8))) =
        List.count z ((targets g vs).map Sum.inl) + unitCount (.inr 0) z + unitCount (.inr 7) z +
          List.count z (insideEnds.map Sum.inr) := by
    have replace := redirect_two ts (tags_nodup _ _ old.unique) a b ha hb different
      orig (.inr 0) (.inr 7) z
    change List.count z (ts.map changed) + unitCount (.inl (head g a)) z +
        unitCount (.inl (head g b)) z =
      List.count z (ts.map orig) + _ + _ at replace
    have ids : ts.map orig = (targets g vs).map Sum.inl := by
      simp [targets, orig, ts, List.map_map, Function.comp_def]
    rw [ids] at replace
    rw [joinList, append_targets, List.count_append, external, xor_internal]
    omega
  refine ⟨(List.nodup_map_inl_append_map_inr _ _).mpr ⟨old.unique, by decide⟩,
    join_all _ _ old.cover (by decide), ?_, ?_⟩
  · rintro (u|i)
    · exact old.basic u
    · rfl
  · rintro (u|i)
    · rw [total, count_inl, count_other_right, old.balance]
      cases he : g.enabled u true <;> simp [unitCount, quota, SlotGraph.xor, he]
    · rw [total, count_other_left, count_inr]
      simp only [unitCount, Sum.inr.injEq]
      change 0 + unitCount (0 : Fin 8) i + unitCount (7 : Fin 8) i + List.count i insideEnds =
        (if (!true || (i == 1 || i == 3 || i == 4 || i == 6)) then 1 else 2)
      exact (by decide : ∀ j : Fin 8, 0 + unitCount 0 j + unitCount 7 j + List.count j insideEnds =
        (if (!true || (j == 1 || j == 3 || j == 4 || j == 6)) then 1 else 2)) i

private theorem targets_flatMap (g : SlotGraph V) (xs : List T) (f : T → List V) :
    targets g (xs.flatMap f) = xs.flatMap (fun x => targets g (f x)) := by
  simp [targets, tags, List.flatMap_assoc, List.map_flatMap]

/-! ### Replacing slots by relay chains -/

private def bundle (s : RelaySites V I) (u : V) : List (RelayVertex V I) :=
  match s.site u with | none => [.inl u] | some i => [.inl u, .inr (i, false), .inr (i, true)]

private theorem relay_cubic [DecidableEq V] [DecidableEq I] (g : SlotGraph V) (vs : List V)
    (old : Cubic g vs) (s : RelaySites V I) (straight : ∀ i, g.enabled (s.home i) true = false) :
    ∃ next, Cubic (addRelays g s) next := by
  let out := addRelays g s
  let owner := fun x : RelayVertex V I => x.elim id (fun i => s.home i.1)
  have own (u) (v) (mem : v ∈ bundle s u) : owner v = u := by
    rcases v with v | ⟨i, b⟩
    · cases h : s.site u <;> simpa [bundle, h, owner] using mem
    · apply (s.identifies u i).mp
      cases h : s.site u with
      | none => simp [bundle, h] at mem
      | some _ => cases b <;> simpa [bundle, h, eq_comm] using mem
  have bundlesND : (vs.flatMap (bundle s)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨?_, old.unique.imp ?_⟩
    · intro u _
      cases h : s.site u <;> simp [bundle, h]
    · intro u v ne
      exact List.disjoint_left.mpr fun z hu hv => ne ((own u z hu).symm.trans (own v z hv))
  have bundlesAll (z : RelayVertex V I) : z ∈ vs.flatMap (bundle s) := by
    apply List.mem_flatMap.mpr
    rcases z with v|⟨i, b⟩
    · exact ⟨v, old.cover _, by cases h : s.site v <;> simp [bundle, h]⟩
    · exact ⟨s.home i, old.cover _, by cases b <;> simp [bundle, (s.identifies _ _).mpr rfl]⟩
  have chunk (u : V) : targets out (bundle s u) =
      (match s.site u with
        | none => []
        | some i => [.inr (i, false), .inr (i, true), .inr (i, true)]) ++
      (targets g [u]).map Sum.inl := by
    cases h : s.site u with
    | none => simp [out, targets, head, tags, slots, bundle, h, addRelays, List.map_map]
    | some i =>
      have home := (s.identifies u i).mp h
      have off := home ▸ straight i
      simp [out, targets, head, tags, slots, bundle, h, addRelays, old.basic, off, home]
  have first (v : V) :
      List.count (.inl v) (targets out (vs.flatMap (bundle s))) = List.count v (targets g vs) := by
    have original : targets g vs = vs.flatMap (fun u => targets g [u]) := by
      simp [targets, tags, List.map_flatMap]
    rw [original, targets_flatMap, List.count_flatMap, List.count_flatMap]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro u _
    simp only [Function.comp_apply, chunk, List.count_append, count_inl]
    cases s.site u <;> simp
  have second (i : I) (b : Bool) :
      List.count (.inr (i, b)) (targets out (vs.flatMap (bundle s))) =
        List.count (s.home i) vs * (if b then 2 else 1) := by
    have chunkCount (u) : List.count (.inr (i, b)) (targets out (bundle s u)) =
        unitCount u (s.home i) * (if b then 2 else 1) := by
      rw [chunk, List.count_append, count_other_left, Nat.add_zero]
      by_cases eq : u = s.home i
      · rw [(s.identifies u i).mpr eq.symm]
        cases b <;> simp [unitCount, eq]
      · cases site : s.site u with
        | none => simp [unitCount, eq]
        | some j =>
          have ne : j ≠ i := fun e => eq ((s.identifies u i).mp (e ▸ site)).symm
          cases b <;> simp [unitCount, ne, eq]
    rw [targets_flatMap, List.count_flatMap]
    simp only [Function.comp_def, chunkCount, List.sum_map_mul_right]
    congr 1
    have singletons : vs.flatMap (fun u => [u]) = vs :=
      (List.flatMap_pure_eq_map id vs).trans (List.map_id vs)
    simpa only [singletons, Function.comp_def, count_one, List.count_nil, Nat.zero_add] using
      (List.count_flatMap (l := vs) (f := fun u => [u]) (x := s.home i)).symm
  refine ⟨_, bundlesND, bundlesAll, ?_, ?_⟩
  · rintro (u|⟨i, b⟩)
    · exact old.basic _
    · cases b <;> rfl
  · rintro (u|⟨i, b⟩)
    · exact (first u).trans (old.balance u)
    · rw [second, List.count_eq_one_of_mem old.unique (old.cover _)]
      cases b <;> rfl

/-! ### Installing the routed patches -/

private def Proper [DecidableEq V] (g : SlotGraph V) := ∃ vs, Cubic g vs
private def Live (g : SlotGraph V) (t : Tag V) := g.enabled t.1 t.2 = true
private def LivePair (g : SlotGraph V) (c : Coupling V) := Live g c.1 ∧ Live g c.2

private def LivePatch (g : SlotGraph V) : Patch V → Prop
  | .single c => LivePair g c
  | .crossing c d => LivePair g c ∧ LivePair g d

private theorem wire_proper {V : Type} [DecidableEq V] (g : SlotGraph V) (h : Proper g) (n : Nat)
    (c : Fin n → Coupling V) (diff : ∀ i, (c i).1 ≠ (c i).2)
    (live : ∀ i, LivePair g (c i)) : Proper (wireAll g n c) := by
  match n with
  | 0 => exact h
  | k + 1 =>
    obtain ⟨vs, old⟩ := h
    have cons := xor_cubic g vs old _ _ (diff 0) (live 0).1 (live 0).2
    let g' := g.xor (c 0).1 (c 0).2
    let rest := fun i : Fin k => liftPair (c i.succ)
    exact wire_proper g' ⟨_, cons⟩ k rest (fun i => liftPair_ne (diff i.succ))
      (fun i => live i.succ)

private theorem cross_proper [DecidableEq V] (g : SlotGraph V) (h : Proper g) (c d : Coupling V)
    (diff : c.1 ≠ c.2) (live : LivePair g c) (across : LivePair g d) : Proper (crossed g c d) := by
  obtain ⟨vs, h⟩ := h
  let single := g.xor c.1 c.2
  have old := xor_cubic g vs h _ _ diff live.1 live.2
  have line (i) : single.enabled ((rungSites V).home i) true = false := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl <;> rfl
  have core := relay_cubic single _ old (rungSites V) line
  apply wire_proper (crossCore g c) core 5 (mini d) (mini_diff d)
  intro i
  rcases (by decide : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i with
    rfl|rfl|rfl|rfl|rfl
  · exact ⟨across.1, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, across.2⟩

private theorem install_proper [DecidableEq V] (g : SlotGraph V) (op : Patch V) (cubic : Proper g)
    (valid : op.Valid) (live : LivePatch g op) :
    @Proper _ (install g op).decEq (install g op).graph := by
  cases op with
  | single c =>
    obtain ⟨vs, h⟩ := cubic
    exact ⟨_, xor_cubic g vs h _ _ valid live.1 live.2⟩
  | crossing c d => exact cross_proper g cubic c d valid live.1 live.2

private theorem program_proper {W : Type} [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (cubic : Proper g) (ok : ∀ op ∈ ops, (op.map loc).Valid)
    (live : ∀ op ∈ ops, LivePatch g (op.map loc)) :
    @Proper _ (patchProgram g loc ops).decEq (patchProgram g loc ops).graph := by
  match ops with
  | [] => exact cubic
  | op :: ops =>
    let a := install g (op.map loc)
    let _ := a.decEq
    have full := install_proper g (op.map loc) cubic (ok _ (by simp)) (live _ (by simp))
    apply program_proper a.graph (a.original ∘ loc) ops full
    · intro t ht
      have ht' := ok t (List.mem_cons_of_mem _ ht)
      cases t <;> exact map_valid a.original a.injective _ ht'
    · intro t ht
      have outside := live t (List.mem_cons_of_mem _ ht)
      cases t <;> simpa [a, LivePatch, LivePair, Live, Patch.map, install_enabled] using outside

/-! ### The host cycle and its stations -/

private def StationOK [DecidableEq V] (g : Station V) : Prop :=
  Proper g.close ∧ g.enabled g.exit true = false

private theorem append_ok [DecidableEq V] [DecidableEq W] (g : Station V) (h : Station W)
    (left : StationOK g) (right : StationOK h) : StationOK (g.append h) := by
  obtain ⟨⟨xs, a⟩, ea⟩ := left
  obtain ⟨⟨ys, b⟩, eb⟩ := right
  let out := (g.append h).close
  let oldA := fun t : Tag V => Sum.inl (β := W) (head g.close t)
  let oldB := fun t : Tag W => Sum.inr (α := V) (head h.close t)
  let fA := fun t : Tag V => if t = (g.exit, false) then Sum.inr h.entry else oldA t
  let fB := fun t : Tag W => if t = (h.exit, false) then Sum.inl g.entry else oldB t
  have srcA : targets out (xs.map Sum.inl) = (tags g.close xs).map fA := by
    apply map_targets xs Sum.inl (fun _ _ => rfl)
    intro u s en
    change g.enabled u s = true at en
    by_cases eq : u = g.exit
    · subst u
      cases s <;> simp_all [out, close, append, fA]
    · simp [out, close, append, fA, oldA, head, eq]
  have srcB : targets out (ys.map Sum.inr) = (tags h.close ys).map fB := by
    apply map_targets ys Sum.inr (fun _ _ => rfl)
    intro u s en
    change h.enabled u s = true at en
    by_cases eq : u = h.exit
    · subst u
      cases s <;> simp_all [out, close, append, fB]
    · simp [out, close, append, fB, oldB, head, eq]
  have eqA : oldA (g.exit, false) = .inl g.entry := by simp [oldA, head, close]
  have eqB : oldB (h.exit, false) = .inr h.entry := by simp [oldB, head, close]
  have total (z : Sum V W) : List.count z (targets out (joinList xs ys)) =
      List.count z ((targets g.close xs).map Sum.inl) +
        List.count z ((targets h.close ys).map Sum.inr) := by
    have hi := redirect_count _ (tags_nodup _ _ a.unique) (g.exit, false)
      ((tags_mem _ _ _).mpr ⟨a.cover _, a.basic _⟩) oldA (.inr h.entry) z
    have lo := redirect_count _ (tags_nodup _ _ b.unique) (h.exit, false)
      ((tags_mem _ _ _).mpr ⟨b.cover _, b.basic _⟩) oldB (.inl g.entry) z
    change List.count z ((tags g.close xs).map fA) + unitCount (oldA _) z = _ at hi
    change List.count z ((tags h.close ys).map fB) + unitCount (oldB _) z = _ at lo
    rw [eqA] at hi
    rw [eqB] at lo
    rw [joinList, append_targets, List.count_append, srcA, srcB]
    simp only [targets, List.map_map, Function.comp_def, oldA, oldB] at hi lo ⊢
    omega
  refine ⟨⟨joinList xs ys, (List.nodup_map_inl_append_map_inr _ _).mpr ⟨a.unique, b.unique⟩,
    join_all _ _ a.cover b.cover, ?_, ?_⟩, eb⟩
  · rintro (u|v)
    · exact a.basic u
    · exact b.basic v
  · rintro (u|v)
    · rw [total, count_inl, count_other_right, Nat.add_zero]
      exact a.balance _
    · rw [total, count_inr, count_other_left, Nat.zero_add]
      exact b.balance _

private theorem double_ok : StationOK doubleStation := by
  exact ⟨⟨List.finRange 2, by decide, by decide, by decide, by decide⟩, rfl⟩

private theorem clause_ok : StationOK ThreeOr.clauseStation := by
  exact ⟨⟨List.finRange 24, by decide, by decide, by decide, by decide⟩, rfl⟩

private theorem line_ok [DecidableEq V] [DecidableEq W] (g : Station V) (h : Station W)
    (a : StationOK g) (b : StationOK h) (n : Nat) : StationOK (line g h n) := by
  induction n with
  | zero => exact b
  | succ n ih => exact append_ok g (line g h n) a ih

private theorem base_proper (m r n : Nat) : Proper (Base.base m r n) := by
  have pair := append_ok doubleStation doubleStation double_ok double_ok
  exact (line_ok _ _ clause_ok (line_ok _ _ double_ok (line_ok _ _ pair pair n) r) m).1

private theorem mixed_proper (ops : List (Patch (Base.Branch m r n))) (valid : ∀ o ∈ ops, o.Valid) :
    let output := patchProgram (Base.base m r n) Base.vertex ops
    @Proper _ output.decEq output.graph := by
  apply program_proper _ _ _ (base_proper _ _ _)
  · intro o mem
    exact map_valid Base.vertex Base.vertex_inj o (valid o mem)
  · intro o _
    cases o with
    | single a => exact ⟨Base.branch_enabled _ _, Base.branch_enabled _ _⟩
    | crossing a b =>
      exact ⟨⟨Base.branch_enabled _ _, Base.branch_enabled _ _⟩,
        Base.branch_enabled _ _, Base.branch_enabled _ _⟩

/-! ### Transferring the count to the listed graph -/

private theorem targets_perm {xs ys : List V} (p : xs.Perm ys) (g : SlotGraph V) :
    (targets g xs).Perm (targets g ys) :=
  (p.flatMap_right (fun u => (slots g u).map (u, ·))).map (head g)

private theorem numbering_cubic [DecidableEq V] (g : SlotGraph V) (num : Numbering V)
    (h : Proper g) :
    Cubic (num.renumber g) (List.finRange num.size) := by
  obtain ⟨vs, old⟩ := h
  have inj {u v} (e : num.encode u = num.encode v) : u = v := by
    simpa [num.left] using congrArg num.decode e
  have nd : (vs.map num.encode).Nodup := old.unique.map (@inj)
  have covers (v : Fin num.size) : v ∈ vs.map num.encode :=
    List.mem_map.mpr ⟨num.decode v, old.cover _, num.right v⟩
  have unique := List.nodup_finRange num.size
  have perm : (vs.map num.encode).Perm (List.finRange num.size) :=
    (List.perm_ext_iff_of_nodup nd unique).mpr
      (fun v => iff_of_true (covers v) (List.mem_finRange v))
  have dest : targets (num.renumber g) (vs.map num.encode) = (targets g vs).map num.encode := by
    rw [map_targets (g := g) vs num.encode (fun u b => by simp [Numbering.renumber, num.left])
      (fun t => num.encode (head g t)) (fun u b _ => by simp [Numbering.renumber, num.left, head])]
    simp [targets, List.map_map, Function.comp_def]
  refine ⟨unique, List.mem_finRange, fun v => old.basic _, ?_⟩
  intro v
  rw [← (targets_perm perm _).count_eq v, dest, ← num.right v,
    List.count_map_of_injective _ _ (@inj)]
  simpa [quota, Numbering.renumber, num.left, num.right] using old.balance (num.decode v)

private theorem numbered_cubic (F : Formula n) :
    Cubic (Layout.numberedGraph F) (List.finRange (Layout.numbering F).size) := by
  let _ := (Layout.routedGraph F).decEq
  exact numbering_cubic (Layout.routedGraph F).graph (Layout.numbering F)
    (mixed_proper (Layout.routedProgram F) (Layout.routed_valid F))

private theorem map_edges (g : SlotGraph (Fin k)) :
    (Layout.arcs g).map Prod.snd = targets g (List.finRange k) := by
  simp [Layout.arcs, targets, tags, slots, head, List.map_flatMap, List.map_map, Function.comp_def]

/-- Exact directed degree on every printed ordinal vertex. Incoming arcs are
    counted in the explicit edge list, so every parallel slot is counted. -/
private theorem degree_pair (F : Formula n) (v : Fin (Layout.numbering F).size) :
    let g := Layout.numberedGraph F
    let ins := ((Layout.arcs g).filter fun e => decide (e.2 = v)).length
    let outs := (slots g v).length
    (ins = 1 ∧ outs = 2) ∨ (ins = 2 ∧ outs = 1) := by
  dsimp only
  let g := Layout.numberedGraph F
  have h := numbered_cubic F
  have eq := h.balance v
  rw [← map_edges, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at eq
  have inteq : ((Layout.arcs g).filter (fun e => decide (e.2 = v))).length = quota g v := eq
  have base := h.basic v
  change g.enabled v false = true at base
  change (_ = 1 ∧ (slots g v).length = 2) ∨ (_ = 2 ∧ (slots g v).length = 1)
  cases eb : g.enabled v true
  · exact Or.inr ⟨by simpa [quota, eb] using inteq, by simp [slots, base, eb]⟩
  · exact Or.inl ⟨by simpa [quota, eb] using inteq, by simp [slots, base, eb]⟩

private theorem count_arcs_source (g : SlotGraph (Fin k)) (v : Fin k) :
    ((Layout.arcs g).filter (fun e => decide (e.1.1 = v))).length = (slots g v).length := by
  let block (u : Fin k) := (slots g u).map (fun b => ((u, b), g.dest u b))
  let predicate (e : (Fin k × Bool) × Fin k) := decide (e.1.1 = v)
  obtain ⟨pre, post, eq⟩ := List.append_of_mem (List.mem_finRange v)
  have hp : (List.finRange k).Perm (v :: pre ++ post) := eq ▸ List.perm_middle
  have hnot : v ∉ pre ++ post := (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange k))).1
  have hs := ((hp.flatMap_right block).filter predicate).length_eq
  change (((List.finRange k).flatMap block).filter predicate).length = _
  rw [hs]
  have hr : (((pre ++ post).flatMap block).filter predicate) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨u, hu, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    simp [predicate, show u ≠ v from fun he => hnot (he ▸ hu)]
  change (((v :: (pre ++ post)).flatMap block).filter predicate).length = _
  rw [List.flatMap_cons, List.filter_append, hr, List.append_nil]
  simp [predicate, block, List.filter_map, Function.comp_def]

/-- The outgoing edge occurrences of a numbered vertex count its enabled slots. -/
theorem directedGraph_count_outgoing (F : Formula n) (v : Fin (Layout.numbering F).size) :
    (Layout.directedGraph F).edges.countP (fun e => e.1 == v.val) =
      ([false, true].filter ((Layout.numberedGraph F).enabled v)).length := by
  change _ = (slots (Layout.numberedGraph F) v).length
  rw [Layout.directedGraph, Layout.listed, List.countP_map, List.countP_eq_length_filter,
    ← count_arcs_source (Layout.numberedGraph F) v]
  congr 2

/-- Each declared vertex of the emitted graph has occurrence degrees (one in, two out)
or (two in, one out), counting parallel arcs separately. -/
theorem directedGraph_degree_pair (F : Formula n) (v : ℕ)
    (hv : v ∈ (Layout.directedGraph F).vertices) :
    let g := Layout.directedGraph F
    let outCount := g.edges.countP (fun e => e.1 == v)
    let inCount := g.edges.countP (fun e => e.2 == v)
    (outCount = 1 ∧ inCount = 2) ∨ (outCount = 2 ∧ inCount = 1) := by
  let sz := (Layout.numbering F).size
  have hlt : v < sz := Layout.mem_listed_vertex.mp hv
  let w : Fin sz := ⟨v, hlt⟩
  let g := Layout.numberedGraph F
  have hs : (Layout.directedGraph F).edges.countP (fun e => e.1 == v) = (slots g w).length :=
    directedGraph_count_outgoing F w
  have ht : (Layout.directedGraph F).edges.countP (fun e => e.2 == v) =
      ((Layout.arcs g).filter (fun e => decide (e.2 = w))).length := by
    rw [Layout.directedGraph, Layout.listed, List.countP_map, List.countP_eq_length_filter]
    congr 2
  dsimp only
  rw [hs, ht]
  exact (degree_pair F w).elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)

-- The two enabled entry slots of a relay print as two occurrences of the same arc.
private example :
    ((Layout.listed doubleStation.close).edges.filter (· == (0, 1))).length = 2 := by
  decide

end Cslib.Complexity.Plesnik.Degree
