/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNetworkTerms
public import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native direction and copy count from a physical motif descriptor

Read the AB and CD widths in columns one and three. The grid construction uses their maximum
to choose its number of copies, then both old widths determine the two direction coordinates.
The selector header length is shared by all eight announced supply fields.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativeMotifGrid

open WordRAM SixPartyLayout

private abbrev row : Fin 13 := 0
private abbrev resolution : Fin 13 := 1
private abbrev power : Fin 13 := 2
private abbrev one : Fin 13 := 3
private abbrev address : Fin 13 := 4
private abbrev ab : Fin 13 := 5
private abbrev cd : Fin 13 := 6
private abbrev maximum : Fin 13 := 7
private abbrev span : Fin 13 := 8
/-- Number of base blocks in this motif. -/
abbrev copies : Fin 13 := 9
/-- Total selector header length. -/
abbrev header : Fin 13 := 10
/-- AB direction in the fixed base grid. -/
abbrev abDir : Fin 13 := 11
/-- CD direction in the fixed base grid. -/
abbrev cdDir : Fin 13 := 12

/-- A fixed read-only query of the two physical demand lengths. -/
def code : Code .exact 13 :=
  ram_exact[one ← #1; address ← row + one; ab ← *address; address ← #3; address ← row + address;
    cd ← *address; if ab < cd then [maximum ← cd] else [maximum ← ab];
    span ← power * resolution; copies ← maximum / span; copies ← copies + one;
    header ← copies * power; abDir ← ab / header; abDir ← abDir + one;
    cdDir ← cd / header; cdDir ← cdDir + one]

/-- Read back both original widths together with the computed copy count, selector header
and directions. These registers feed the admission test for the same motif. -/
theorem exec_reads {w p B N : ℕ} (old : Demand → ℕ) (x : Data 13)
    (base : x.regs 0 = p) (res : x.regs 1 = B) (powAt : x.regs 2 = N)
    (abAt : x.mem (p + 1) = old .ab) (cdAt : x.mem (p + 3) = old .cd)
    (posB : 0 < B) (posN : 0 < N) (addressFit : Fits w (p + 3))
    (spanFit : Fits w (N * B)) (sizeFit : Fits w ((max (old .ab) (old .cd) + 1) * N)) :
    let u := gridCopies old B N
    ∃ y, ExecWithin w code x y 18 ∧ y.mem = x.mem ∧ y.regs copies = u ∧ y.regs header = u * N ∧
      y.regs abDir = gridDirection old B N .ab ∧ y.regs cdDir = gridDirection old B N .cd ∧
      y.regs 5 = old .ab ∧ y.regs 6 = old .cd := by
  intro u
  let M := max (old .ab) (old .cd)
  have good : N * B ≠ 0 := Nat.mul_ne_zero posN.ne' posB.ne'
  have udef : u = M / (N * B) + 1 := rfl
  have up : 0 < u := Nat.zero_lt_succ _
  have headerPos := Nat.mul_ne_zero up.ne' posN.ne'
  have qle := Nat.div_le_self M (N * B)
  have cap := sizeFit.of_le (Nat.le_mul_of_pos_right (M + 1) posN)
  have hFit := sizeFit.of_le (Nat.mul_le_mul_right N (show u ≤ M + 1 by omega))
  have aa := le_max_left (old .ab) (old .cd)
  have cc := le_max_right (old .ab) (old .cd)
  have small (k : ℕ) (hk : k ≤ M + 1) := cap.of_le hk
  have fa := addressFit.of_le (show p + 1 ≤ _ by omega)
  have three := addressFit.of_le (Nat.le_add_left 3 p)
  have unit := three.of_le (by decide : 1 ≤ 3)
  have facts (e : Demand) (hw : old e ≤ M) :
      Fits w (old e / (u * N)) ∧ Fits w (old e / (u * N) + 1) := by
    have := Nat.div_le_self (old e) (u * N)
    exact ⟨small _ (by omega), small _ (by omega)⟩
  have aFits := facts .ab aa
  have cFits := facts .cd cc
  have divFit := small (M / (N * B)) (by omega)
  have copyFit := small u (by omega)
  by_cases lt : old .ab < old .cd
  · have eq : old .cd = M := (max_eq_right lt.le).symm
    apply WP.exists_execWithin
    wram_exec [code, base, res, powAt, abAt, cdAt, fa, three, unit, addressFit, spanFit, lt,
      eq, good, divFit, copyFit, hFit, headerPos, aFits.1, aFits.2, cFits.1, cFits.2, ← udef]
    exact ⟨rfl, rfl, rfl, rfl, congrArg (fun t => t / (u * N) + 1) eq.symm, rfl, eq.symm⟩
  · have eq : old .ab = M := (max_eq_left (Nat.le_of_not_gt lt)).symm
    apply WP.exists_execWithin
    wram_exec [code, base, res, powAt, abAt, cdAt, fa, three, unit, addressFit, spanFit, lt,
      eq, good, divFit, copyFit, hFit, headerPos, aFits.1, aFits.2, cFits.1, cFits.2, ← udef]
    exact ⟨rfl, rfl, rfl, congrArg (fun t => t / (u * N) + 1) eq.symm, rfl, eq.symm, rfl⟩

/-- The query reads the two width words written by the descriptor pass. It includes the
constant-copy case when both old widths vanish. -/
theorem exec {w p B N : ℕ} (old : Demand → ℕ) (x : Data 13)
    (base : x.regs 0 = p) (res : x.regs 1 = B) (powAt : x.regs 2 = N)
    (abAt : x.mem (p + 1) = old .ab) (cdAt : x.mem (p + 3) = old .cd)
    (posB : 0 < B) (posN : 0 < N) (addressFit : Fits w (p + 3))
    (spanFit : Fits w (N * B)) (sizeFit : Fits w ((max (old .ab) (old .cd) + 1) * N)) :
    let u := gridCopies old B N
    ∃ y, ExecWithin w code x y 18 ∧ y.mem = x.mem ∧ y.regs copies = u ∧ y.regs header = u * N ∧
      y.regs abDir = gridDirection old B N .ab ∧ y.regs cdDir = gridDirection old B N .cd := by
  obtain ⟨y, run, mem, count, head, a, c, _, _⟩ :=
    exec_reads old x base res powAt abAt cdAt posB posN addressFit spanFit sizeFit
  exact ⟨y, run, mem, count, head, a, c⟩

/-- On a chosen grid summand the numeric query returns its two direction indices and the
common header of all its actual supply widths, including zero length payloads. -/
theorem selected_exec {K X T L : Type} [Field K] [AddGroup T] {d out : ℕ}
    {G : Geometry X T L d} {A : G.InputNetwork K} {first : Bool} {pad : Equiv.Perm T}
    {S : ShrinkGrid K} {term : G.PackedTerm A first out pad} (data : S.SelectedGridTerm A term)
    (m : G.Motif) (x : Data 13) {w p : ℕ} :
    let old := term.order.demandAt A.width m
    x.regs 0 = p → x.regs 1 = S.resolution → x.regs 2 = S.power →
    x.mem (p + 1) = old .ab → x.mem (p + 3) = old .cd →
    0 < S.resolution → 0 < S.power → Fits w (p + 3) → Fits w (S.power * S.resolution) →
    Fits w ((max (old .ab) (old .cd) + 1) * S.power) →
    ∃ y, ExecWithin w code x y 18 ∧ y.mem = x.mem ∧
      y.regs copies = gridCopies old S.resolution S.power ∧
      y.regs abDir = (data.direction m .ab).val ∧ y.regs cdDir = (data.direction m .cd).val ∧
      ∀ e, term.width m e = y.regs header + ((data.choice m).val e).val := by
  intro old base res powAt abAt cdAt posB posN addr den size
  obtain ⟨y, run, mem, u, head, a, c⟩ := exec old x base res powAt abAt cdAt posB posN addr den size
  refine ⟨y, run, mem, u, a.trans (data.direction_eq m .ab).symm,
    c.trans (data.direction_eq m .cd).symm, fun e => ?_⟩
  rw [head, data.width_eq m]
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.NativeMotifGrid
