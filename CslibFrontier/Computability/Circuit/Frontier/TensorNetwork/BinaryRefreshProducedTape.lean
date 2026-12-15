/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshNativeJob
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedNativeTapeFields

/-!
# Read the selected refresh arguments from a produced history tape

The refresh record keys select the original tie word and the original
incident arc. The same definitions also work when these keys have been
embedded into the address family of a later terminal position.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PartyTensor PortRefresh RotationMap Cslib.WordRAM
open RotationMap.NativeRefreshScalar SixPartyLayout SixPartyLayout.NativeOccurrenceReplay

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

local notation "node" => physicalNode (L := L) (ports := ports) (hn := hn)
  (nl := nl) (slots := slots) v
local notation "T" => nativeTemplate (hn := hn) (nl := nl) (slots := slots) term v
local notation "RecordsAt" => Records (ports := ports) (pad := pad) v

/-- The actual prepared record key of one numbered tie end. -/
def nativeTieKey (a : TieEnd (finProdFinEquiv.symm v.1).2) : RecordsAt :=
  .tie a.1 a.2

/-- The actual prepared record key of one numbered incident arc. -/
def nativeArcKey (e : ports.PortArcs (finProdFinEquiv.symm v.1).2) : RecordsAt :=
  .arc e

variable (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
  (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots term).width e))

local notation "demand" => nativeDemand (hn := hn) (nl := nl) (slots := slots) term v h bits
local notation "supply" => nativeArcBits (hn := hn) (nl := nl) (slots := slots) term v bits

/-- The tie record contains the exact argument of the selected native template. -/
theorem prepareWord_nativeTie (a : TieEnd (node).2) :
    prepareWord term v h bits (nativeTieKey v a) = some ⟨_, demand a.1 a.2⟩ := rfl

/-- The arc record contains the exact admitted-width argument of the selected native template. -/
theorem prepareWord_nativeArc (e : ports.PortArcs (node).2) :
    prepareWord term v h bits (nativeArcKey v e) = some ⟨_, supply e⟩ := rfl

variable {V E W F : Type} [Finite V] {src dst : E → V} {src' dst' : F → W}
  {original : WidthNetwork src dst K} {terminal : WidthNetwork src' dst' K}
  {place : V → W} {Address : W → Type}
  (eval : PreparedContraction original terminal place Address) (host : W)
  (choice : eval.Hidden host) (external : (e : F) → BitString (terminal.width e))
  {count : ℕ} (order : Address host ≃ Fin count)

/-- A refresh port is read from the actual lifted record keys of the same selected history. -/
structure TapePort where
  /-- The inclusion of this port's records in the complete prepared history. -/
  key : RecordsAt → Address host
  /-- Each lifted key reads this port's actual prepared value. -/
  prepare : ∀ a, eval.prepare host choice external (key a) = prepareWord term v h bits a

/-- The immediate numbered refresh evaluator keeps its own record addresses. -/
def TapePort.localPort : TapePort term v h bits
    (preparedTerm (hn := hn) (nl := nl) (slots := slots) term) v h bits :=
  ⟨id, fun _ => rfl⟩

variable (port : TapePort term v h bits eval host choice external)

/-- The padding job uses the original tie at its lifted address and the actual template width. -/
def TapePort.padding (a : TieEnd (node).2) (destination : ℕ) :
    PreparedContraction.PaddingDemand (eval.sourceLayout host choice external order) :=
  PreparedContraction.PaddingDemand.ofPrepare eval host choice external order
    (port.key (nativeTieKey v a)) (demand a.1 a.2)
    ((port.prepare _).trans (prepareWord_nativeTie term v h bits a))
    destination (∑ _ : Fin (T).copies, (T).base a.1) ((T).fits a.1)

/-- The incident header and payload start at their field offset on the supplied tape. -/
def TapePort.arcBaseAt (gatherBase : ℕ) (e : ports.PortArcs (node).2) : ℕ :=
  eval.gatheredAddressAt host choice external order gatherBase (port.key (nativeArcKey v e))

/-- The incident header and payload on the canonical gathered tape. -/
def TapePort.arcBase (e : ports.PortArcs (node).2) : ℕ :=
  TapePort.arcBaseAt term v h bits eval host choice external order port
    (eval.outputBase host choice external order) e

local notation "tiePadding" => TapePort.padding term v h bits eval host choice external order port

/-- The produced native padding supplies the original tie word with its exact template padding. -/
theorem TapePort.read_tie (memory : ℕ → ℕ) (a : TieEnd (node).2) (destination : ℕ)
    (read : ∀ j : Fin (∑ _ : Fin (T).copies, (T).base a.1), memory (destination + j.val) =
      (BitString.zeroExtend
        (eval.sourceWords host choice external order (port.key (nativeTieKey v a))) j).toNat)
    (j : Fin (∑ _ : Fin (T).copies, (T).base a.1)) :
    memory (destination + j.val) = (BitString.zeroExtend (demand a.1 a.2) j).toNat :=
  eval.paddedWord_of_prepare host choice external order (port.key (nativeTieKey v a))
    (demand a.1 a.2) ((port.prepare _).trans (prepareWord_nativeTie term v h bits a))
    memory destination _ read j

private theorem transport_bit {a b : ℕ} (eq : a = b) (word : BitString a) (j : Fin b) :
    (eq ▸ word) j = word (Fin.cast eq.symm j) := by
  subst b
  rfl

variable (gatherBase : ℕ)

local notation "arcBase" => TapePort.arcBaseAt term v h bits eval host choice external order port
  gatherBase

/-- The produced supply tape supplies the exact header and payload of the selected port. -/
theorem TapePort.read_arc_at (memory : ℕ → ℕ) (e : ports.PortArcs (node).2)
    (read : ∀ i : Fin ((eval.sourceLayout host choice external order).width
      (port.key (nativeArcKey v e))), memory (arcBase e + i.val) =
      (eval.sourceWords host choice external order (port.key (nativeArcKey v e)) i).toNat)
    (j : Fin ((T).copies * (T).headerWidth + (T).payload e.val)) :
    memory (arcBase e + j.val) = ((T).inputBits (node).2 supply e j).toNat := by
  have literal := eval.gatheredWordAt_of_prepare host choice external order
    (port.key (nativeArcKey v e)) (supply e)
    ((port.prepare _).trans (prepareWord_nativeArc term v h bits e)) gatherBase memory read
    (Fin.cast ((T).width_eq e.val).symm j)
  exact literal.trans (congrArg Bool.toNat (transport_bit ((T).width_eq e.val) (supply e) j).symm)

/-- The native selector reads the header in place at the start of the gathered arc word. -/
theorem TapePort.read_header_at (memory : ℕ → ℕ) (e : ports.PortArcs (node).2)
    (read : ∀ i : Fin ((eval.sourceLayout host choice external order).width
      (port.key (nativeArcKey v e))), memory (arcBase e + i.val) =
      (eval.sourceWords host choice external order (port.key (nativeArcKey v e)) i).toNat)
    (i : Fin (T).copies) (j : Fin (T).headerWidth) :
    memory (arcBase e + i.val * (T).headerWidth + j.val) =
      (((SelectorField.equivBits (T).copies (T).headerWidth ((T).payload e.val)).symm
        ((T).inputBits (node).2 supply e)).header i j).toNat := by
  let pos : Fin ((T).copies * (T).headerWidth + (T).payload e.val) :=
    finSumFinEquiv (.inl (finProdFinEquiv (i, j)))
  let fields := SelectorField.equivBits (T).copies (T).headerWidth ((T).payload e.val)
  have atHeader : fields (fields.symm ((T).inputBits (node).2 supply e)) pos =
      ((T).inputBits (node).2 supply e) pos :=
    congrFun (fields.apply_symm_apply _) pos
  have header : ((T).inputBits (node).2 supply e) pos =
      (fields.symm ((T).inputBits (node).2 supply e)).header i j := by
    rw [← atHeader]
    simp only [pos, fields, SelectorField.equivBits, Equiv.coe_fn_mk,
      Equiv.symm_apply_apply, Sum.elim_inl]
  have address : pos.val = i.val * (T).headerWidth + j.val := by
    change j.val + (T).headerWidth * i.val = _
    ac_rfl
  have literal := TapePort.read_arc_at term v h bits eval host choice external order port gatherBase
    memory e
    read pos
  rw [address, ← Nat.add_assoc, header] at literal
  exact literal

/-- Configure the native gather/scatter column source using the produced addresses. -/
noncomputable def TapePort.copySourcesAt (tieWidths tieBits : TieEnd (node).2 → ℕ)
    (widths : ℕ) :
    CopySources (G := ports) (columnCount := (T).arcCount) (node).2 :=
  ⟨tieWidths, tieBits, arcBase, widths, (T).arcOrder⟩

variable (demands : List (PreparedContraction.PaddingDemand
  (eval.sourceLayout host choice external order)))

/-- Produced tie and arc fields establish the actual refresh scatter image. -/
theorem TapePort.copyImage_at (memory : ℕ → ℕ)
    (gathered : ∀ (key : Address host)
      (i : Fin ((eval.sourceLayout host choice external order).width key)),
      memory (eval.gatheredAddressAt host choice external order gatherBase key + i.val) =
        (eval.sourceWords host choice external order key i).toNat)
    (paddedAt : ∀ d ∈ demands, ∀ i : Fin d.width,
      memory (d.destination + i.val) =
        (BitString.zeroExtend (eval.sourceWords host choice external order d.key) i).toNat)
    (rows : RowsLayout (T).extra)
    (tieWidths tieBits : TieEnd (node).2 → ℕ) (widths : ℕ)
    (padded : ∀ a, tiePadding a (tieBits a) ∈ demands)
    (safe : CopySources.Before (T).table (node).2 (T).payload
      (TapePort.copySourcesAt term v h bits eval host choice external order port gatherBase
        tieWidths tieBits widths) (u := (T).copies) (s := (T).headerWidth) rows.scatter.rows)
    (tieLayout : ∀ a, rows.scatter.columns (((T).rowShape (node).2 (nl (node).2)).order.symm
      (.inl a)) = ⟨tieBits a, tieWidths a, 0⟩)
    (arcLayout : ∀ e, rows.scatter.columns (((T).rowShape (node).2 (nl (node).2)).order.symm
      (.inr e)) = ⟨arcBase e + (T).copies * (T).headerWidth,
        widths + ((T).arcOrder.symm e.val).val, (T).arcCount⟩)
    (tieWidthsRead : ∀ a, memory (tieWidths a) = (T).base a.1)
    (widthsRead : ∀ (i : Fin (T).table.count) (j : Fin (T).arcCount),
      memory (widths + (T).arcCount * i.val + j.val) = (T).table.width i ((T).arcOrder j)) :
    CopySources.Image (T).table (node).2 rows ((T).rowShape (node).2 (nl (node).2))
      ((plan L N).blockWidth (node).1) (T).payload demand
      ((T).inputBits (node).2 supply) memory
      (TapePort.copySourcesAt term v h bits eval host choice external order port gatherBase
        tieWidths tieBits widths) where
  tie_layout := tieLayout
  arc_layout := arcLayout
  tie_width_before := safe.tie_widths
  tie_bits_before := safe.tie_words
  widths_before := safe.width_table
  arc_bits_before := safe.arc_words
  tie_width := tieWidthsRead
  tie_bits a j := TapePort.read_tie term v h bits eval host choice external order port memory a
    (tieBits a) (paddedAt _ (padded a)) j
  width_read := widthsRead
  arc_bits e j := TapePort.read_arc_at term v h bits eval host choice external order port gatherBase
    memory e
    (gathered (port.key (nativeArcKey v e))) j

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
