/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Compute all seven workspace fields of one shrinking level

For fixed degree and output arity, the counts and address increments are affine functions of
the suffix volume. The two rankings each contribute one sentinel beyond the initial 16 words.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.ArenaSetup

open WordRAM Geometry ShrinkVertexStep

/-- Coefficients per suffix position, before adding the alignment and sentinel words. -/
def scales (j out : ℕ) : Arena :=
  let d := 2 ^ j
  let nodes := 2 ^ tagBits d
  let src := d * 2 ^ shrinkBits j 0
  let bundles := d * nodes
  let motifs := bundles * (3 * quarter d)
  let desc := 6 * src + bundles
  let slots := desc + 12 * motifs
  let count := nodes * out
  let rankBase := slots + 6 * count
  let widths := rankBase + 16 * count + 2 * nodes
  ⟨motifs, desc, slots, count, rankBase, widths, widths + count⟩

def layout (a : Arena) (volume base : ℕ) : Arena :=
  ⟨volume * a.motifs, base + volume * a.desc, base + volume * a.slots + 16,
    volume * a.count, base + volume * a.rankBase + 16, base + volume * a.widths + 18,
    (base + volume * a.widths + 18) + volume * a.count⟩

theorem layout_eq (n j r out base : ℕ) :
    layout (scales j out) (n * 2 ^ r) base = arena n j r out base := by
  have bits : shrinkBits j r = shrinkBits j 0 + r := by simp [shrinkBits, Nat.add_assoc]
  have src : arcCount n j r = (n * 2 ^ r) * (2 ^ j * 2 ^ shrinkBits j 0) := by
    change n * 2 ^ j * 2 ^ shrinkBits j r = _
    rw [bits, pow_add]
    ring
  simp only [layout, scales, arena, src, bundleCount, NativeChildDartTable.dartBase,
    NativeChildRankProducer.rankBase]
  congr 1 <;> ring

private abbrev one : Fin 20 := 0
private abbrev nReg : Fin 20 := 1
private abbrev suffix : Fin 20 := 2
private abbrev baseReg : Fin 20 := 3
private abbrev sz16 : Fin 20 := 4
private abbrev sz18 : Fin 20 := 5
private abbrev mf : Fin 20 := 6
private abbrev df : Fin 20 := 7
private abbrev sf : Fin 20 := 8
private abbrev cf : Fin 20 := 9
private abbrev rf : Fin 20 := 10
private abbrev wf : Fin 20 := 11
private abbrev volume : Fin 20 := 12
abbrev motifs : Fin 20 := 13
abbrev desc : Fin 20 := 14
abbrev slots : Fin 20 := 15
abbrev count : Fin 20 := 16
abbrev rankBase : Fin 20 := 17
abbrev widths : Fin 20 := 18
abbrev routes : Fin 20 := 19

def code : Code .exact 20 := ram_exact[
  volume ← one <<< suffix; volume ← nReg * volume;
  motifs ← volume * mf; desc ← volume * df; desc ← baseReg + desc;
  slots ← volume * sf; slots ← baseReg + slots; slots ← slots + sz16;
  count ← volume * cf;
  rankBase ← volume * rf; rankBase ← baseReg + rankBase; rankBase ← rankBase + sz16;
  widths ← volume * wf; widths ← baseReg + widths; widths ← widths + sz18;
  routes ← widths + count]

def initial (n j r out base : ℕ) (mem : ℕ → ℕ) : Data 20 :=
  let a := scales j out
  ⟨![1, n, r, base, 16, 18, a.motifs, a.desc, a.slots, a.count, a.rankBase, a.widths,
    0, 0, 0, 0, 0, 0, 0, 0], mem⟩

def read (x : Data 20) : Arena :=
  ⟨x.regs motifs, x.regs desc, x.regs slots, x.regs count, x.regs rankBase,
    x.regs widths, x.regs routes⟩

/-- Compute the exact arena used by both the interior and terminal register banks. -/
theorem exec {w : ℕ} (n j r out base : ℕ) (mem : ℕ → ℕ)
    (span : Fits w (2 ^ r)) (vol : Fits w (n * 2 ^ r))
    (space : Fits w (arena n j r out base).routes) :
    ∃ y, ExecWithin w code (initial n j r out base mem) y 16 ∧
      read y = arena n j r out base ∧ y.mem = mem := by
  let a := scales j out
  let v := n * 2 ^ r
  rw [← layout_eq] at space
  change Fits w (base + v * a.widths + 18 + v * a.count) at space
  have m : a.motifs ≤ a.slots := by
    change _ ≤ _ + 12 * a.motifs
    omega
  have d : a.desc ≤ a.slots := Nat.le_add_right ..
  have s : a.slots ≤ a.rankBase := Nat.le_add_right ..
  have rk : a.rankBase ≤ a.widths := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have fits (f : ℕ) (le : f ≤ a.widths) : Fits w (v * f) :=
    space.of_le ((Nat.mul_le_mul_left v le).trans (by omega))
  have addr (f : ℕ) (le : f ≤ a.widths) : Fits w (base + v * f) :=
    space.of_le ((Nat.add_le_add_left (Nat.mul_le_mul_left v le) base).trans (by omega))
  have plus (f : ℕ) (le : f ≤ a.widths) : Fits w (base + v * f + 16) :=
    space.of_le ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left v le) base)
      16).trans (by omega))
  let x := initial n j r out base mem
  let y : Data 20 :=
    ⟨![1, n, r, base, 16, 18, a.motifs, a.desc, a.slots, a.count, a.rankBase, a.widths, v,
      v * a.motifs, base + v * a.desc, base + v * a.slots + 16, v * a.count,
      base + v * a.rankBase + 16, base + v * a.widths + 18,
      base + v * a.widths + 18 + v * a.count], mem⟩
  refine ⟨y, Exec.within ?_, (layout_eq n j r out base), rfl⟩
  change Exec w code x y 16
  have h0 : x.regs one = 1 := rfl
  have hn : x.regs nReg = n := rfl
  have hr : x.regs suffix = r := rfl
  have hb : x.regs baseReg = base := rfl
  have h4 : x.regs sz16 = 16 := rfl
  have h5 : x.regs sz18 = 18 := rfl
  have h6 : x.regs mf = a.motifs := rfl
  have h7 : x.regs df = a.desc := rfl
  have h8 : x.regs sf = a.slots := rfl
  have h9 : x.regs cf = a.count := rfl
  have h10 : x.regs rf = a.rankBase := rfl
  have h11 : x.regs wf = a.widths := rfl
  apply WP.Exact.exec
  wram_exec [code, h0, hn, hr, hb, h4, h5, h6, h7, h8, h9, h10, h11,
    show 1 <<< r = 2 ^ r by simp [Nat.shiftLeft_eq], span, show n * 2 ^ r = v from rfl, vol,
    fits _ (m.trans (s.trans rk)), fits _ (d.trans (s.trans rk)), addr _ (d.trans (s.trans rk)),
    fits _ (s.trans rk), addr _ (s.trans rk), plus _ (s.trans rk),
    space.of_le (Nat.le_add_left _ _), fits _ rk, addr _ rk, plus _ rk,
    fits _ le_rfl, addr _ le_rfl, space.of_le (Nat.le_add_right _ _), space]
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.ArenaSetup
