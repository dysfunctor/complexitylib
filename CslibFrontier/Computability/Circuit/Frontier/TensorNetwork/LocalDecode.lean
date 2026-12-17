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
* `Recipe.realized`: the association list of the realized cases of a finite family.

## Main results

* `Recipe.lookup_realized`: a realized table answers every realized key, for congruent values.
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

@[simp] theorem Reg.eval_word (input : List Bool) (regs pos : List ℕ) :
    (Reg.word pos).eval input regs = BitString.lsbValue (pos.map (input.getD · false)) :=
  rfl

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

/-- An operation yields a recipe on some registers: it pushes the recipe on every stack. -/
def TOp.Yields (regs : List ℕ) (o : TOp) (R : LocalRecipe) : Prop :=
  ∀ stack, o.step regs stack = R :: stack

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

/-! ### Postfix programs with replaced leaves

The leaves of local data are addressed by paths: the child of a rekeyed stage and the upper
stage of an append are child `0`, and lower stage `i` of an append is child `i + 1`. -/

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
