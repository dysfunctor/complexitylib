/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram

/-!
# Counter programs with calls

Counter programs (`Turing.CounterProgram`) keep a constant number of counters. Here procedures over
the same registers and expressions (`Turing.CounterProgram.Expr`) also call each other, recursively,
so the number of stored registers grows with the depth of the calls. One machine runs every such
program (`Turing.CounterProgram.WithCalls.computableInSpace`). Composing procedures is a call
inside one program, so there is a single encoding of the call stack. A proof about a program does
not see that encoding: it bounds the encoded registers of each procedure, and a call charges those
of the caller.

Each procedure has its own local registers. A procedure starts with its arguments in its first
local registers and all other local registers zero. Its value is the content of local register `0`
when its body ends. As for counter programs, a register outside the list reads `0`. Global
registers are shared by all procedures: they are charged once, and calls do not save them.
Primitives (`Turing.CounterProgram.WithCalls.Prim`) are fixed functions of arguments and the input
word, computed in linear space without frames.

The semantics is total. A call of a procedure that the program does not have runs the body
`skip`, so its value is its first argument, or `0` without arguments; a primitive that the program
does not have has value `0`.

## Main definitions

* `Turing.CounterProgram.WithCalls.Stmt`: statements: assignment, input read, access to the global
  registers, primitive, sequence, branch, loop and call.
* `Turing.CounterProgram.WithCalls.Prim`: primitives.
* `Turing.CounterProgram.WithCalls`: a list of procedure bodies and a list of primitives.
* `Turing.CounterProgram.WithCalls.Runs`: the runs of a statement within widths and a budget.
* `Turing.CounterProgram.WithCalls.Returns`: the value of a procedure on arguments.

## Main results

* `Turing.CounterProgram.getD_write`: reading a written register.
* `Turing.CounterProgram.WithCalls.width_cons`: the width of registers, with the `simp` lemmas
  `width_nil` and `width_replicate_zero`.
* `Turing.CounterProgram.WithCalls.Runs.fits_start`,
  `Turing.CounterProgram.WithCalls.Runs.fits_end`: the width of the registers.
-/

public section

namespace Turing

namespace CounterProgram

/-- The registers `r` with `v` in register `i`, extended by zeros as needed. -/
@[expose] def write (r : List ℕ) : ℕ → ℕ → List ℕ
  | 0, v => v :: r.tail
  | i + 1, v => r.headD 0 :: write r.tail i v

theorem getD_write (r : List ℕ) (i v j : ℕ) :
    (write r i v).getD j 0 = if j = i then v else r.getD j 0 := by
  induction i generalizing r j with
  | zero => cases r <;> cases j <;> simp [write]
  | succ i ih =>
    cases r <;> cases j <;>
      simp only [write, List.headD, List.tail, List.getD_cons_zero, List.getD_cons_succ, ih,
        List.getD_nil] <;> simp

/-- The value that a read stores for an input bit: `1` for `true`, `0` for `false` and `2` past
the end of the input. -/
@[expose] def readCode : Option Bool → ℕ
  | some true => 1
  | some false => 0
  | none => 2

namespace WithCalls

/-- Statements of counter programs with calls. Tests compare two expressions, which read the
local registers. -/
inductive Stmt where
  | skip
  /-- Store the value of an expression in a local register. -/
  | assign (i : ℕ) (e : Expr)
  /-- Store in local register `i` the code of the input bit at the position given by `e`
  (`Turing.CounterProgram.readCode`). -/
  | read (i : ℕ) (e : Expr)
  /-- Copy global register `j` to local register `i`. -/
  | load (i j : ℕ)
  /-- Store the value of an expression in global register `j`. -/
  | store (j : ℕ) (e : Expr)
  /-- Store in local register `i` the value of primitive `k` on the values of the arguments and
  the input word. -/
  | prim (i k : ℕ) (args : List Expr)
  | seq (s t : Stmt)
  /-- Run `s` if the value of `a` is less than that of `b`, and `t` otherwise. -/
  | ite (a b : Expr) (s t : Stmt)
  /-- Repeat the body while the value of `a` is less than that of `b`. -/
  | loop (a b : Expr) (s : Stmt)
  /-- Store in local register `i` the value of procedure `p` on the values of the arguments. If
  the program has no procedure `p`, its body is `skip` (`Turing.CounterProgram.WithCalls.body`),
  and the value is the first argument, or `0` without arguments. -/
  | call (i p : ℕ) (args : List Expr)
  deriving Inhabited, DecidableEq

open MultiTapeTM in
/-- A primitive: a function of arguments and the input word, computed in space linear in the
arguments and logarithmic in the length of the word. It pushes no frames. -/
structure Prim where
  /-- The function. -/
  f : List ℕ × List Bool → ℕ
  inSpace : ComputableInSpaceWithOutput f (encProd (encList encNat) encBits) encNat
    fun x => (encList encNat x.1).length + Nat.log2 x.2.length

open MultiTapeTM in
/-- The primitive with value `0`. -/
@[expose] def Prim.zero : Prim := ⟨fun _ => 0, ComputableInSpaceWithOutput.budget_const 0⟩

end WithCalls

end CounterProgram

/-- A counter program with calls: the bodies of its procedures, by number, and its primitives. -/
structure CounterProgram.WithCalls where
  /-- The bodies of the procedures. -/
  procs : List CounterProgram.WithCalls.Stmt
  /-- The primitives. -/
  prims : List CounterProgram.WithCalls.Prim := []

namespace CounterProgram.WithCalls

open MultiTapeTM

/-- The body of procedure `p`; it is `skip` if there is no such procedure, so that a call of it
returns its first argument. -/
@[expose] def body (P : WithCalls) (p : ℕ) : Stmt := P.procs.getD p .skip

/-- Primitive `k`; it has value `0` if there is no such primitive. -/
@[expose] def prim (P : WithCalls) (k : ℕ) : Prim := P.prims.getD k .zero

/-- The encoded length of registers. -/
@[expose] def width (r : List ℕ) : ℕ := (encList encNat r).length

/-! ### The width of registers -/

@[simp] theorem width_nil : width [] = 0 := rfl

@[simp] theorem width_cons (a : ℕ) (r : List ℕ) :
    width (a :: r) = 2 * (encNat a).length + 1 + width r := by
  simp only [width, Cslib.Encoding.length_encList, List.map_cons, List.sum_cons,
    List.length_cons]
  ring

@[simp] theorem width_replicate_zero (k : ℕ) : width (List.replicate k 0) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, width_cons, ih]; simp; omega

/-- The global registers `x.1` have width at most `G` and the local registers `x.2` width at
most `W`. -/
abbrev Fits (W G : ℕ) (x : List ℕ × List ℕ) : Prop := width x.1 ≤ G ∧ width x.2 ≤ W

/-- `P.Runs w W G s (g, r) n (g', r')`: on the input word `w`, the statement `s` takes the global
registers `g` and the local registers `r` to `g'` and `r'`. Whenever a statement starts or ends,
the global registers have width at most `G` and the local ones width at most `W`
(`Turing.CounterProgram.WithCalls.Fits`). The local registers that wait at calls nested in `s`
cost at most `n`: a call charges the width of the caller's local registers plus one to the budget
of the callee. Calls share the global registers and do not save them. -/
inductive Runs (P : WithCalls) (w : List Bool) (W G : ℕ) :
    Stmt → List ℕ × List ℕ → ℕ → List ℕ × List ℕ → Prop
  | skip {x : List ℕ × List ℕ} {n : ℕ} : Fits W G x → Runs P w W G .skip x n x
  | assign {i : ℕ} {e : Expr} {g r : List ℕ} {n : ℕ} :
    Fits W G (g, r) → Fits W G (g, write r i (e.eval r)) →
    Runs P w W G (.assign i e) (g, r) n (g, write r i (e.eval r))
  | read {i : ℕ} {e : Expr} {g r : List ℕ} {n : ℕ} :
    Fits W G (g, r) → Fits W G (g, write r i (readCode w[e.eval r]?)) →
    Runs P w W G (.read i e) (g, r) n (g, write r i (readCode w[e.eval r]?))
  | load {i j : ℕ} {g r : List ℕ} {n : ℕ} :
    Fits W G (g, r) → Fits W G (g, write r i (g.getD j 0)) →
    Runs P w W G (.load i j) (g, r) n (g, write r i (g.getD j 0))
  | store {j : ℕ} {e : Expr} {g r : List ℕ} {n : ℕ} :
    Fits W G (g, r) → Fits W G (write g j (e.eval r), r) →
    Runs P w W G (.store j e) (g, r) n (write g j (e.eval r), r)
  | prim {i k : ℕ} {args : List Expr} {g r : List ℕ} {n : ℕ} :
    Fits W G (g, r) → Fits W G (g, write r i ((P.prim k).f (args.map (·.eval r), w))) →
    Runs P w W G (.prim i k args) (g, r) n (g, write r i ((P.prim k).f (args.map (·.eval r), w)))
  | seq {s t : Stmt} {x x₁ x₂ : List ℕ × List ℕ} {n : ℕ} :
    Runs P w W G s x n x₁ → Runs P w W G t x₁ n x₂ → Runs P w W G (.seq s t) x n x₂
  | ite_lt {a b : Expr} {s t : Stmt} {x x' : List ℕ × List ℕ} {n : ℕ} :
    a.eval x.2 < b.eval x.2 → Runs P w W G s x n x' → Runs P w W G (.ite a b s t) x n x'
  | ite_ge {a b : Expr} {s t : Stmt} {x x' : List ℕ × List ℕ} {n : ℕ} :
    b.eval x.2 ≤ a.eval x.2 → Runs P w W G t x n x' → Runs P w W G (.ite a b s t) x n x'
  | loop_ge {a b : Expr} {s : Stmt} {x : List ℕ × List ℕ} {n : ℕ} :
    Fits W G x → b.eval x.2 ≤ a.eval x.2 → Runs P w W G (.loop a b s) x n x
  | loop_lt {a b : Expr} {s : Stmt} {x x₁ x₂ : List ℕ × List ℕ} {n : ℕ} :
    a.eval x.2 < b.eval x.2 → Runs P w W G s x n x₁ → Runs P w W G (.loop a b s) x₁ n x₂ →
    Runs P w W G (.loop a b s) x n x₂
  | call {i p : ℕ} {args : List Expr} {g r g' r' : List ℕ} {n n₁ : ℕ} :
    Fits W G (g, r) → Runs P w W G (P.body p) (g, args.map (·.eval r)) n₁ (g', r') →
    Fits W G (g', write r i (r'.getD 0 0)) → width r + 1 + n₁ ≤ n →
    Runs P w W G (.call i p args) (g, r) n (g', write r i (r'.getD 0 0))

namespace Runs

variable {P : WithCalls} {w : List Bool} {W G : ℕ} {s : Stmt} {x x' : List ℕ × List ℕ} {n : ℕ}

/-- The registers fit when a statement starts. -/
theorem fits_start (h : P.Runs w W G s x n x') : Fits W G x := by
  induction h <;> assumption

/-- The registers fit when a statement ends. -/
theorem fits_end (h : P.Runs w W G s x n x') : Fits W G x' := by
  induction h <;> assumption

/-- A larger budget. -/
theorem mono {n' : ℕ} (h : P.Runs w W G s x n x') (hn : n ≤ n') : P.Runs w W G s x n' x' := by
  induction h generalizing n' with
  | skip hx => exact .skip hx
  | assign hx hx' => exact .assign hx hx'
  | read hx hx' => exact .read hx hx'
  | load hx hx' => exact .load hx hx'
  | store hx hx' => exact .store hx hx'
  | prim hx hx' => exact .prim hx hx'
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ hn) (ih₂ hn)
  | ite_lt hc _ ih => exact .ite_lt hc (ih hn)
  | ite_ge hc _ ih => exact .ite_ge hc (ih hn)
  | loop_ge hx hc => exact .loop_ge hx hc
  | loop_lt hc _ _ ih₁ ih₂ => exact .loop_lt hc (ih₁ hn) (ih₂ hn)
  | call hx hbody hx' hc _ => exact .call hx hbody hx' (hc.trans hn)

end Runs

/-- `P.Returns w W G p g args n v`: on the input word `w`, procedure `p` returns `v`, in its local
register `0`, from the global registers `g` and the arguments `args`, within widths `W` and `G`
and budget `n`. -/
@[expose] def Returns (P : WithCalls) (w : List Bool) (W G p : ℕ) (g args : List ℕ) (n v : ℕ) :
    Prop :=
  ∃ x, P.Runs w W G (P.body p) (g, args) n x ∧ x.2.getD 0 0 = v

end CounterProgram.WithCalls

end Turing
