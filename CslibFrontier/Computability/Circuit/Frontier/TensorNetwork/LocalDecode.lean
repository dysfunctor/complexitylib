/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeBundle

/-!
# Decoding local recipes from register programs

A generic decoder turns a constant head and some input bits into a local recipe. The head is a
list, indexed by the value of some layout bits, of pairs of a register program and a postfix
program of recipe operations.

* A register program (`Recipe.Reg`, `Recipe.runRegs`) computes a list of numbers: each register
  is either the value of the input bits at given positions, or a table lookup keyed by the
  values of earlier registers.
* A postfix program (`Recipe.TOp`, `Recipe.evalOps`) builds a recipe on a stack. Its leaves
  pick stage data from a list of alternatives keyed by the values of some registers; its inner
  operations rekey the top recipe or compose it with lower recipes below it.

Everything here is plain list code, except `Recipe.realized`, the noncomputable association
list of the realized cases of a finite family, which fills the tables of a constant head.

## Main definitions

* `Recipe.Reg`, `Recipe.Reg.eval`, `Recipe.runRegs`: register programs.
* `Recipe.TOp`, `Recipe.TOp.step`, `Recipe.evalOps`: postfix recipe programs.
* `Recipe.decodeRecipe`: the generic decoder.
* `Recipe.realized`: the association list of the realized cases of a finite family.
* `Recipe.LocalData.flatten`: the postfix program of local data, with singleton picks.
* `Recipe.LocalData.flattenWith`: the postfix program of the shape of local data, with the
  leaf at each path replaced by a given operation.

## Main results

* `Recipe.lookup_realized`: a realized table answers every realized key, for congruent values.
* `Recipe.getD_runRegs`: each register holds its value on the registers before it.
* `Recipe.evalOps_flatten`: the postfix program of local data evaluates to its recipe.
* `Recipe.evalOps_flattenWith`: so does the program with replaced leaves, when every replaced
  leaf yields the recipe of the leaf at its path (`Recipe.LocalData.Picks`).
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

/-! ### Register programs -/

/-- The key of some register numbers: the values of these registers (`0` past the end). -/
def keyOfRegs (regs keys : List ℕ) : List ℕ :=
  keys.map (regs.getD · 0)

/-- One register of a register program. -/
inductive Reg
  /-- The value, least significant bit first, of the input bits at the given positions
  (`false` past the end of the input). -/
  | word (pos : List ℕ)
  /-- The entry of a table at the key of some earlier registers (`0` on a miss). -/
  | look (keys : List ℕ) (table : List (List ℕ × ℕ))
  deriving DecidableEq, Repr

/-- The value of a register on some input bits and the values of the registers before it. -/
def Reg.eval (input : List Bool) (regs : List ℕ) : Reg → ℕ
  | .word pos => BitString.lsbValue (pos.map (input.getD · false))
  | .look keys table => (table.lookup (keyOfRegs regs keys)).getD 0

/-- Run a register program: append the value of each register in turn. -/
def runRegs (input : List Bool) (prog : List Reg) : List ℕ :=
  prog.foldl (fun rs g => rs ++ [g.eval input rs]) []

theorem keyOfRegs_congr {regs regs' keys : List ℕ}
    (h : ∀ k ∈ keys, regs.getD k 0 = regs'.getD k 0) : keyOfRegs regs keys = keyOfRegs regs' keys :=
  List.map_congr_left h

@[simp] theorem Reg.eval_word (input : List Bool) (regs pos : List ℕ) :
    (Reg.word pos).eval input regs = BitString.lsbValue (pos.map (input.getD · false)) :=
  rfl

theorem Reg.eval_look_of_lookup {input : List Bool} {regs keys : List ℕ}
    {table : List (List ℕ × ℕ)} {n : ℕ} (h : table.lookup (keyOfRegs regs keys) = some n) :
    (Reg.look keys table).eval input regs = n := by
  simp [Reg.eval, h]

@[simp] theorem runRegs_nil (input : List Bool) : runRegs input [] = [] :=
  rfl

theorem runRegs_concat (input : List Bool) (prog : List Reg) (g : Reg) :
    runRegs input (prog ++ [g]) = runRegs input prog ++ [g.eval input (runRegs input prog)] := by
  simp [runRegs, List.foldl_append]

@[simp] theorem length_runRegs (input : List Bool) (prog : List Reg) :
    (runRegs input prog).length = prog.length := by
  induction prog using List.reverseRecOn with
  | nil => rfl
  | append_singleton prog g ih => simp [runRegs_concat, ih]

/-- Running a prefix of a register program gives the prefix of its registers. -/
theorem runRegs_take (input : List Bool) (prog : List Reg) (i : ℕ) :
    runRegs input (prog.take i) = (runRegs input prog).take i := by
  induction prog using List.reverseRecOn with
  | nil => simp
  | append_singleton prog g ih =>
    rw [runRegs_concat]
    rcases Nat.lt_or_ge i (prog.length + 1) with hi | hi
    · rcases Nat.lt_or_ge i prog.length with hi' | hi'
      · rw [List.take_append_of_le_length hi'.le, ih,
          List.take_append_of_le_length (by simpa using hi'.le)]
      · have hi'' : i = prog.length := by omega
        subst hi''
        rw [List.take_append_of_le_length le_rfl, List.take_length,
          List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    · rw [List.take_of_length_le (by simpa using hi), List.take_of_length_le (by simpa using hi),
        runRegs_concat]

/-- A register keeps its value in every later prefix of the program. -/
theorem getD_runRegs_take (input : List Bool) (prog : List Reg) {k i : ℕ} (h : k < i) :
    (runRegs input (prog.take i)).getD k 0 = (runRegs input prog).getD k 0 := by
  rw [runRegs_take, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt h]

/-- Each register holds its value on the registers before it. -/
theorem getD_runRegs (input : List Bool) (prog : List Reg) {i : ℕ} (h : i < prog.length) :
    (runRegs input prog).getD i 0 = prog[i].eval input (runRegs input (prog.take i)) := by
  have hsplit : prog.take (i + 1) = prog.take i ++ [prog[i]] :=
    List.take_succ_eq_append_getElem h
  have hlen : (runRegs input (prog.take i)).length = i := by simp; omega
  rw [← getD_runRegs_take input prog (Nat.lt_succ_self i), hsplit, runRegs_concat]
  simp [List.getD_eq_getElem?_getD, hlen]

/-! ### Postfix recipe programs -/

/-- One operation of a postfix recipe program. Leaves pick their data from alternatives keyed by
the values of some registers. -/
inductive TOp
  /-- Push the recipe of the picked stage data of a shrinking stage. -/
  | shrink (keys : List ℕ) (alts : List (List ℕ × StageData))
  /-- Push the recipe of the picked stage data of a refresh stage. -/
  | refresh (keys : List ℕ) (alts : List (List ℕ × CopyStageData))
  /-- Push the identity recipe with `fields` addresses and the picked received width. -/
  | identity (fields : ℕ) (keys : List ℕ) (alts : List (List ℕ × ℕ))
  /-- Rekey the top recipe. -/
  | rekey (route : List (Option ℕ))
  /-- Compose the top recipe with the `lower` recipes below it (the deepest is lower recipe
  `0`). -/
  | append (lower : ℕ) (route : LocalRecipe.Route)

/-- One step of a postfix recipe program on a stack (top first). -/
def TOp.step (regs : List ℕ) (stack : List LocalRecipe) : TOp → List LocalRecipe
  | .shrink keys alts =>
    ((alts.lookup (keyOfRegs regs keys)).map StageData.recipe).getD .empty :: stack
  | .refresh keys alts =>
    ((alts.lookup (keyOfRegs regs keys)).map CopyStageData.recipe).getD .empty :: stack
  | .identity fields keys alts =>
    LocalRecipe.identity fields ((alts.lookup (keyOfRegs regs keys)).getD 0) :: stack
  | .rekey route => (stack.headD .empty).rekey route :: stack.tail
  | .append lower route =>
    (stack.headD .empty).compose (stack.tail.take lower).reverse route :: stack.tail.drop lower

/-- Run a postfix recipe program on some registers: the recipe on top of the final stack. -/
def evalOps (regs : List ℕ) (ops : List TOp) : LocalRecipe :=
  (ops.foldl (TOp.step regs) []).headD .empty

/-- The generic decoder: run the register program and the postfix program of the head entry at
the value of the layout bits, on the halo bits. -/
def decodeRecipe (head : List (List Reg × List TOp)) (lam halo : List Bool) : LocalRecipe :=
  let p := head.getD (BitString.lsbValue lam) ([], [])
  evalOps (runRegs halo p.1) p.2

theorem decodeRecipe_of_getElem? {head : List (List Reg × List TOp)} {lam : List Bool}
    {prog : List Reg} {ops : List TOp}
    (h : head[BitString.lsbValue lam]? = some (prog, ops)) (halo : List Bool) :
    decodeRecipe head lam halo = evalOps (runRegs halo prog) ops := by
  simp [decodeRecipe, List.getD_eq_getElem?_getD, h]

/-- An operation yields a recipe on some registers: it pushes the recipe on every stack. -/
def TOp.Yields (regs : List ℕ) (o : TOp) (R : LocalRecipe) : Prop :=
  ∀ stack, o.step regs stack = R :: stack

theorem TOp.yields_shrink {regs keys : List ℕ} {alts : List (List ℕ × StageData)}
    {data : StageData} (h : alts.lookup (keyOfRegs regs keys) = some data) :
    (TOp.shrink keys alts).Yields regs data.recipe := fun _ => by
  simp [TOp.step, h]

theorem TOp.yields_refresh {regs keys : List ℕ} {alts : List (List ℕ × CopyStageData)}
    {data : CopyStageData} (h : alts.lookup (keyOfRegs regs keys) = some data) :
    (TOp.refresh keys alts).Yields regs data.recipe := fun _ => by
  simp [TOp.step, h]

theorem TOp.yields_identity {regs keys : List ℕ} {alts : List (List ℕ × ℕ)} {fields width : ℕ}
    (h : alts.lookup (keyOfRegs regs keys) = some width) :
    (TOp.identity fields keys alts).Yields regs (LocalRecipe.identity fields width) := fun _ => by
  simp [TOp.step, h]

/-! ### Realized tables -/

/-- A list of pairs looks up the value of a member whose key determines its value. -/
theorem lookup_map_of_mem {J α : Type*} {l : List J} {key : J → List ℕ} {val : J → α} {j : J}
    (hj : j ∈ l) (cong : ∀ j' ∈ l, key j' = key j → val j' = val j) :
    (l.map fun j => (key j, val j)).lookup (key j) = some (val j) := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    by_cases h : key j = key a
    · simp [h, cong a List.mem_cons_self h.symm]
    · have hj' : j ∈ l := by
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact absurd rfl h
        · exact hj'
      have hb : (key j == key a) = false := by simpa using h
      simp only [List.map_cons, List.lookup, hb]
      exact ih hj' fun j' hj'' => cong j' (List.mem_cons_of_mem a hj'')

/-- The association list of the realized cases of a finite family: the key and the value of
every member satisfying `P`. -/
noncomputable def realized {J α : Type*} [Fintype J] (P : J → Prop) [DecidablePred P]
    (key : J → List ℕ) (val : J → α) : List (List ℕ × α) :=
  (Finset.univ.filter P).toList.map fun j => (key j, val j)

/-- **A realized table answers every realized key**, when realized members with equal keys
have equal values. -/
theorem lookup_realized {J α : Type*} [Fintype J] {P : J → Prop} [DecidablePred P]
    {key : J → List ℕ} {val : J → α}
    (cong : ∀ j j', P j → P j' → key j = key j' → val j = val j') {j : J} (hj : P j) :
    (realized P key val).lookup (key j) = some (val j) :=
  lookup_map_of_mem (by simpa using hj) fun j' hj' hk =>
    cong j' j (by simpa using hj') hj hk

/-! ### Postfix programs of local data -/

mutual

/-- The postfix program of local data: every leaf is a singleton pick with no keys, and the
lower stages of an append come first, in order, before its upper stage. -/
def LocalData.flatten : LocalData → List TOp
  | .shrink data => [.shrink [] [([], data)]]
  | .refresh data => [.refresh [] [([], data)]]
  | .identity fields width => [.identity fields [] [([], width)]]
  | .rekey data route => data.flatten ++ [.rekey route]
  | .append upper lower route =>
    LocalData.flattenList lower ++ upper.flatten ++ [.append lower.length route]

/-- The concatenated postfix programs of a list of local data. -/
def LocalData.flattenList : List LocalData → List TOp
  | [] => []
  | data :: rest => data.flatten ++ LocalData.flattenList rest

end

mutual

/-- The postfix program of local data pushes its recipe, on every stack. -/
theorem LocalData.foldl_flatten (regs : List ℕ) :
    ∀ (d : LocalData) (stack : List LocalRecipe),
      d.flatten.foldl (TOp.step regs) stack = d.recipe :: stack
  | .shrink data, stack => by
    simp [LocalData.flatten, LocalData.recipe, TOp.step, keyOfRegs]
  | .refresh data, stack => by
    simp [LocalData.flatten, LocalData.recipe, TOp.step, keyOfRegs]
  | .identity fields width, stack => by
    simp [LocalData.flatten, LocalData.recipe, TOp.step, keyOfRegs]
  | .rekey data route, stack => by
    rw [LocalData.flatten, List.foldl_append, LocalData.foldl_flatten regs data]
    simp [TOp.step, LocalData.recipe]
  | .append upper lower route, stack => by
    rw [LocalData.flatten, List.foldl_append, List.foldl_append,
      LocalData.foldl_flattenList regs lower, LocalData.foldl_flatten regs upper]
    simp [TOp.step, LocalData.recipe, LocalData.recipes_eq_map]

/-- The postfix programs of a list of local data push their recipes, the last on top. -/
theorem LocalData.foldl_flattenList (regs : List ℕ) :
    ∀ (l : List LocalData) (stack : List LocalRecipe),
      (LocalData.flattenList l).foldl (TOp.step regs) stack =
        (l.map LocalData.recipe).reverse ++ stack
  | [], stack => rfl
  | data :: rest, stack => by
    rw [LocalData.flattenList, List.foldl_append, LocalData.foldl_flatten regs data,
      LocalData.foldl_flattenList regs rest]
    simp

end

/-- **The postfix program of local data evaluates to its recipe**, on any registers. -/
theorem evalOps_flatten_regs (regs : List ℕ) (d : LocalData) :
    evalOps regs d.flatten = d.recipe := by
  simp [evalOps, LocalData.foldl_flatten]

/-- **The postfix program of local data evaluates to its recipe.** -/
theorem evalOps_flatten (d : LocalData) : evalOps [] d.flatten = d.recipe :=
  evalOps_flatten_regs [] d

/-! ### Postfix programs with replaced leaves

The leaves of local data are addressed by paths: the child of a rekeyed stage and the upper
stage of an append are child `0`, and lower stage `i` of an append is child `i + 1`. -/

mutual

/-- The postfix program of the shape of local data, with the leaf at path `p` replaced by
`pick p`. The program depends on the data only through its shape, routes and identity field
counts. -/
def LocalData.flattenWith : LocalData → (List ℕ → TOp) → List TOp
  | .shrink _, pick => [pick []]
  | .refresh _, pick => [pick []]
  | .identity _ _, pick => [pick []]
  | .rekey data route, pick => data.flattenWith (fun p => pick (0 :: p)) ++ [.rekey route]
  | .append upper lower route, pick =>
    LocalData.flattenWithList lower 1 pick ++ upper.flattenWith (fun p => pick (0 :: p)) ++
      [.append lower.length route]

/-- The concatenated postfix programs with replaced leaves of a list of local data, numbered
from child `i`. -/
def LocalData.flattenWithList : List LocalData → ℕ → (List ℕ → TOp) → List TOp
  | [], _, _ => []
  | data :: rest, i, pick =>
    data.flattenWith (fun p => pick (i :: p)) ++ LocalData.flattenWithList rest (i + 1) pick

end

mutual

/-- The replaced leaves hit: the operation at the path of every leaf yields the leaf's recipe
on the given registers. -/
def LocalData.Picks (regs : List ℕ) : LocalData → (List ℕ → TOp) → Prop
  | .shrink data, pick => (pick []).Yields regs data.recipe
  | .refresh data, pick => (pick []).Yields regs data.recipe
  | .identity fields width, pick => (pick []).Yields regs (LocalRecipe.identity fields width)
  | .rekey data _, pick => data.Picks regs fun p => pick (0 :: p)
  | .append upper lower _, pick =>
    LocalData.PicksList regs lower 1 pick ∧ upper.Picks regs fun p => pick (0 :: p)

/-- The replaced leaves of a list of local data, numbered from child `i`, hit. -/
def LocalData.PicksList (regs : List ℕ) : List LocalData → ℕ → (List ℕ → TOp) → Prop
  | [], _, _ => True
  | data :: rest, i, pick =>
    (data.Picks regs fun p => pick (i :: p)) ∧ LocalData.PicksList regs rest (i + 1) pick

end

mutual

/-- The postfix program with hitting replaced leaves pushes the recipe, on every stack. -/
theorem LocalData.foldl_flattenWith (regs : List ℕ) :
    ∀ (d : LocalData) (pick : List ℕ → TOp), d.Picks regs pick → ∀ stack : List LocalRecipe,
      (d.flattenWith pick).foldl (TOp.step regs) stack = d.recipe :: stack
  | .shrink data, pick, h, stack => by
    simpa [LocalData.flattenWith, LocalData.recipe] using h stack
  | .refresh data, pick, h, stack => by
    simpa [LocalData.flattenWith, LocalData.recipe] using h stack
  | .identity fields width, pick, h, stack => by
    simpa [LocalData.flattenWith, LocalData.recipe] using h stack
  | .rekey data route, pick, h, stack => by
    rw [LocalData.flattenWith, List.foldl_append,
      LocalData.foldl_flattenWith regs data _ (by simpa [LocalData.Picks] using h)]
    simp [TOp.step, LocalData.recipe]
  | .append upper lower route, pick, h, stack => by
    simp only [LocalData.Picks] at h
    rw [LocalData.flattenWith, List.foldl_append, List.foldl_append,
      LocalData.foldl_flattenWithList regs lower 1 pick h.1,
      LocalData.foldl_flattenWith regs upper _ h.2]
    simp [TOp.step, LocalData.recipe, LocalData.recipes_eq_map]

/-- The postfix programs with hitting replaced leaves of a list of local data push their
recipes, the last on top. -/
theorem LocalData.foldl_flattenWithList (regs : List ℕ) :
    ∀ (l : List LocalData) (i : ℕ) (pick : List ℕ → TOp), LocalData.PicksList regs l i pick →
      ∀ stack : List LocalRecipe, (LocalData.flattenWithList l i pick).foldl (TOp.step regs) stack =
        (l.map LocalData.recipe).reverse ++ stack
  | [], _, _, _, stack => rfl
  | data :: rest, i, pick, h, stack => by
    simp only [LocalData.PicksList] at h
    rw [LocalData.flattenWithList, List.foldl_append,
      LocalData.foldl_flattenWith regs data _ h.1,
      LocalData.foldl_flattenWithList regs rest (i + 1) pick h.2]
    simp

end

/-- **The postfix program with replaced leaves evaluates to the recipe**, when the operation at
the path of every leaf yields the leaf's recipe on the registers. -/
theorem evalOps_flattenWith {regs : List ℕ} {d : LocalData} {pick : List ℕ → TOp}
    (h : d.Picks regs pick) : evalOps regs (d.flattenWith pick) = d.recipe := by
  simp [evalOps, LocalData.foldl_flattenWith regs d pick h]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
