/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePrivateWordBounds
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyIteration
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyStartup
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRootEntry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Recover the selected physical memory from only its private words
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

@[expose] def privateWords (e : D ≃ Fin (Fintype.card D)) (xs : List (Stage T v)) :=
  (stageWords Stage.guesses xs).append (stageWords (fun s => s.indices e) xs)

/-- Every selected private word fits when the propagated widths fit. This includes the raw
indices of the refresh and every payload column at every shrinking level. -/
theorem privateWords_fits {r k n : ℕ} {L : Level n T.degree (T.inputLanes r (k + 1))}
    {F : Level (T.outputBases (k + 1) n) T.degree r} {hist : VertexIteration T r (k + 1) L F}
    {N : L.Network K} {M : F.Network K} {xs : List (Stage T v)} (enc : Encodes v r hist N M xs)
    (packed : PackedInputs xs) (i t : Params) (e : D ≃ Fin (Fintype.card D))
    (port base shapes wb : ℕ) {w : ℕ} (widths : ∀ j, N.width j ≤ port)
    (layouts : xs.map Stage.layoutArgs = rootLayouts T i t r (k + 1) n port base shapes wb)
    (caps : ∀ x ∈ rootLayouts T i t r (k + 1) n port base shapes wb,
      Fits w (T.fieldGrowth * (x.cursor.widthBound + 1))) :
    ∀ j, Fits w ((privateWords e xs).get j) := by
  have start (s : Stage T v) ss (eq : xs = s :: ss) : s.cursor.widthBound = port := by
    rw [eq] at layouts
    have hd := congrArg (fun ls : List FrameLayout => ls.head?.map (fun x => x.cursor.widthBound))
      layouts
    exact Option.some.inj hd
  have limit := enc.widths port widths packed start
  have fit (s : Stage T v) (hs : s ∈ xs) : Fits w (T.fieldGrowth * (s.cursor.widthBound + 1)) :=
    caps s.layoutArgs (layouts ▸ List.mem_map_of_mem hs)
  have gs := stageWords_fits xs Stage.guesses (fun s hs j =>
    (fit s hs).of_le (s.guesses_le (limit s hs).1 j))
  have rs := stageWords_fits xs (fun s => s.indices e) (fun s hs j =>
    (fit s hs).of_le (s.indices_le e (limit s hs).2 j))
  exact Fin.addCases (fun j => by
    simpa only [privateWords, InputWords.append, Fin.append_left] using gs j) (fun j => by
    simpa only [privateWords, InputWords.append, Fin.append_right] using rs j)

theorem privateInstall_fits (tape : InputWords) (base : ℕ) (mem : ℕ → ℕ) {w : ℕ}
    (words : ∀ j, Fits w (tape.get j)) (old : ∀ a, Fits w (mem a)) :
    ∀ a, Fits w (tape.install base mem a) := by
  intro a
  dsimp only [InputWords.install]
  split
  · exact words _
  · exact old _

/-- Writing the public interval into the memory containing only the trailing selected words
reconstructs the initial memory of the existing physical iteration. -/
theorem restore_inputs (pub priv : InputWords) (b : ℕ) (old mem : ℕ → ℕ)
    (all : (pub.append priv).Writes b old mem) :
    pub.install b (priv.install (b + pub.size) old) = mem := by
  apply Eq.symm
  apply InputWords.Writes.eq_install
  obtain ⟨head, tail⟩ := InputWords.append_at all.contents
  refine ⟨head, ?_⟩
  intro a ha
  by_cases inTail : b + pub.size ≤ a ∧ a - (b + pub.size) < priv.size
  · let j : Fin priv.size := ⟨a - (b + pub.size), inTail.2⟩
    have eq : b + pub.size + j.val = a := by dsimp [j]; omega
    exact (eq ▸ tail j).trans (eq ▸ (priv.installed (b + pub.size) old j).symm)
  · have out : a < b + pub.size ∨ b + pub.size + priv.size ≤ a := by omega
    have full : a < b ∨ b + (pub.append priv).size ≤ a := by
      dsimp only [InputWords.append]
      omega
    exact (all.outside _ full).trans (priv.outside _ _ out).symm

theorem depth_le_inputLanes (T : BlockTables K D) (v : T.Valid) (suffix k : ℕ) :
    k + 1 ≤ T.inputLanes suffix (k + 1) := by
  have bits : 0 < laneBits T.port 0 T.degrees := by
    rw [degrees_cons v]
    simp only [laneBits]
    omega
  have le := Nat.le_mul_of_pos_right (k + 1) bits
  have eq := T.inputLanes_eq suffix (k + 1)
  exact le.trans ((Nat.le_add_right _ suffix).trans_eq eq.symm)

theorem depth_le_volume (T : BlockTables K D) (v : T.Valid) (suffix k : ℕ) :
    let h := T.inputLanes suffix (k + 1)
    k + 1 ≤ h * 2 ^ h := by
  intro h
  exact (depth_le_inputLanes T v suffix k).trans (Nat.le_mul_of_pos_right h (Nat.two_pow_pos h))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
