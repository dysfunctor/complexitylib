/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.NondetTuring.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Data.List.Fold

/-!
# Unified `CoreQuery` complexity calculus (`coreT`) and trace-checking bounds

Packages the unified query type `CoreQuery` covering both scalar-output (`Sum.inl`) and
list-output (`Sum.inr`) additive Word-RAM verification, its quasilinear budget `coreT`, generic
`CoreComp` combinators (`core_streamMap_inO`, `core_streamFold`, `core_foldl_finish` via
`ComputableInOWithOutput.streamFold_pair_final`, `core_listLength`, `core_memBlock_inO`), and the
prefilter,
snapshot-decoding, and trace-checking bounds (`core_pre_snaps_halt`).

## Main definitions

* `Cslib.WordRAM.CoreQuery`, `Cslib.WordRAM.encCoreQuery`, `Cslib.WordRAM.CoreIn`: unified
  verification query and paired certificate input.
* `Cslib.WordRAM.coreN`, `Cslib.WordRAM.coreW`, `Cslib.WordRAM.coreT`, `Cslib.WordRAM.CoreComp`:
  unified quasilinear budget and `ComputableInOWithOutput` predicate.
* `Cslib.WordRAM.corePrePred`, `Cslib.WordRAM.coreSafeSnaps`, `Cslib.WordRAM.coreHaltFn`:
  guarded prefilter, decoded snapshots, and trace-checking stages.

## Main results

* `Cslib.WordRAM.core_foldl_finish`: single-pass streaming fold with finalizer in `CoreComp`.
* `Cslib.WordRAM.core_memBlock_inO`: quasilinear emission of contiguous memory-block events.
* `Cslib.WordRAM.core_pre_snaps_halt`: combined quasilinear bounds for prefiltering, snapshot
  decoding, and trace checking.
-/

namespace Cslib.WordRAM

open Turing
open Turing.MultiTapeTM (encBits encBool encNat encProd encList encOption encSum encFinFn
  encFinFn_apply length_encFinFn_le undelimit frames listMax streamState streamRun
  streamRun_streamEmit streamState_inv_exact ComputableInDegree length_encProd length_encList_le
  length_encNat_eq_size length_undelimit_le computableInDegree_frames encBool_length_le_two
  le_listMax listMax_le encList_append encBits_apply encOption_some pow_scale_le_of_pos)

private abbrev TMCompO {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (T S : α → ℕ) : Prop := MultiTapeTM.ComputableInOWithOutput f encA encB T S

private abbrev TMPoly {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

/-- Encoded length upper bound for `MemEvent`. -/
public theorem length_encMemEvent_le (e : MemEvent) : (encMemEvent e).length ≤
    4 * ((encNat e.addr).length + (encNat e.time).length + (encNat e.val).length + 4) := by
  rw [encMemEvent_apply, encMemEventFields, length_encProd, length_encProd, length_encProd]
  have := encBool_length_le_two e.isWrite
  dsimp only
  omega

private structure BlockEvState where
  base : ℕ
  time : ℕ
  isWrite : Bool
  idx : ℕ
  deriving DecidableEq

private enc_structure encBlockEvState : BlockEvState where
  base : encNat, time : encNat, isWrite : encBool, idx : encNat

private theorem length_encStepCheckState_le {r : ℕ} (st : StepCheckState r) :
    (encStepCheckState r st).length ≤
      4 * ((encNat st.w).length + (encNat st.stepBound).length + (encNat st.stepIdx).length +
        (encTraceSnap r st.prev).length + 8) := by
  rw [encStepCheckState_apply, encStepCheckStateFields, length_encProd, length_encProd,
    length_encProd, length_encProd, length_encProd]
  have := encBool_length_le_two st.ok
  have := encBool_length_le_two st.started
  dsimp only
  omega

/-- Encoded length upper bound for `zeroSnap r`. -/
public theorem length_encTraceSnap_zero (r : ℕ) :
    (encTraceSnap r (zeroSnap r)).length ≤ r + 4 := by
  rw [encTraceSnap_apply, encTraceSnapFields, length_encProd]
  have h0 : (encNat 0).length = 0 := by decide
  have hregs :=
    length_encFinFn_le r encNat (zeroSnap r).regs (bound := 0) fun _ => by simp [zeroSnap]
  dsimp only [zeroSnap] at hregs ⊢
  rw [h0]
  omega

private theorem length_haltOutputRegAt_le {r : ℕ} (p : Program .additive r) (s : TraceSnap r) :
    (encOption encNat (haltOutputRegAt s 0 p)).length ≤ (encTraceSnap r s).length + 2 := by
  rw [haltOutputRegAt_eq]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  cases p[s.pc]? with
  | none => simp
  | some ins =>
    cases ins with
    | halt i =>
      simp only [encOption_some, List.length_cons]
      have : (encNat (s.regs i)).length ≤ (encFinFn r encNat s.regs).length := by
        rw [encFinFn_apply]
        exact MultiTapeTM.length_le_encList_of_mem encNat (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have := encTraceSnap_regs_length_le r s
      omega
    | _ => simp

/-- Streaming state for emitting memory events across consecutive snapshots. -/
public structure TraceEvState (r : ℕ) where
  /-- Whether at least one snapshot has been observed. -/
  started : Bool
  /-- Index of the next step transition. -/
  idx : ℕ
  /-- Previous snapshot in the trace. -/
  prev : TraceSnap r

/-- Framed tuple encoding of `TraceEvState r`. -/
public enc_structure encTraceEvState (r : ℕ) : TraceEvState r where
  started : encBool, idx : encNat, prev : (encTraceSnap r)

/-- Length and field-size bounds on memory events emitted by `traceMemEventsAux`. -/
public theorem traceMemEventsAux_bounds {r : ℕ} (p : Program .additive r)
    (started : Bool) (idx : ℕ) (prev : TraceSnap r) (snaps : List (TraceSnap r)) :
    (traceMemEventsAux p started idx prev snaps).length ≤ snaps.length ∧
    ∀ e ∈ traceMemEventsAux p started idx prev snaps, e.time ≤ idx + snaps.length ∧
      (encNat e.addr).length ≤ max (encTraceSnap r prev).length
        (listMax (fun s => (encTraceSnap r s).length) snaps) ∧
      (encNat e.val).length ≤ max (encTraceSnap r prev).length
        (listMax (fun s => (encTraceSnap r s).length) snaps) := by
  induction snaps generalizing started idx prev with
  | nil => exact ⟨by simp [traceMemEventsAux], fun _ h => by simp [traceMemEventsAux] at h⟩
  | cons cur rest ih =>
    have hcur_le := le_listMax (f := fun s => (encTraceSnap r s).length)
      (List.mem_cons_self (a := cur) (l := rest))
    have hrest_max : listMax (fun s => (encTraceSnap r s).length) rest ≤
        listMax (fun s => (encTraceSnap r s).length) (cur :: rest) :=
      listMax_le fun s hs =>
        le_listMax (f := fun s => (encTraceSnap r s).length) (List.mem_cons_of_mem cur hs)
    cases started
    · obtain ⟨hl, hm⟩ := ih true 0 cur
      exact ⟨by simp only [traceMemEventsAux, List.length_cons]; omega, fun e he => by
        obtain ⟨h1, h2, h3⟩ := hm e he
        exact ⟨by simp only [List.length_cons]; omega, by omega, by omega⟩⟩
    · obtain ⟨hl, hm⟩ := ih true (idx + 1) cur
      have hstep_len : (stepMemEventsAt (idx + 1) prev cur 0 p).length ≤ 1 := by
        rw [stepMemEventsAt_eq]
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        cases p[prev.pc]? with
        | none => simp
        | some ins =>
          cases ins with
          | op o => cases o <;> simp [stepMemEvents]
          | _ => simp [stepMemEvents]
      refine ⟨by simp only [traceMemEventsAux, List.length_append, List.length_cons]; omega,
        fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · rw [stepMemEventsAt_eq] at he
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at he
        cases hp : p[prev.pc]? with
        | none => simp [hp] at he
        | some ins =>
          rw [hp] at he
          have hreg : ∀ (s : TraceSnap r) (i : Fin r),
              (encNat (s.regs i)).length ≤ (encTraceSnap r s).length := fun s i =>
            (MultiTapeTM.length_le_encList_of_mem encNat (List.mem_ofFn.mpr ⟨i, rfl⟩)).trans
              (encTraceSnap_regs_length_le r s)
          cases ins with
          | op o =>
            cases o with
            | load d a =>
              simp only [stepMemEvents, List.mem_singleton] at he
              subst he
              exact ⟨by simp only [List.length_cons]; omega, (hreg prev a).trans (le_max_left _ _),
                ((hreg cur d).trans hcur_le).trans (le_max_right _ _)⟩
            | store a s =>
              simp only [stepMemEvents, List.mem_singleton] at he
              subst he
              exact ⟨by simp only [List.length_cons]; omega, (hreg prev a).trans (le_max_left _ _),
                (hreg prev s).trans (le_max_left _ _)⟩
            | _ => simp [stepMemEvents] at he
          | _ => simp [stepMemEvents] at he
      · obtain ⟨h1, h2, h3⟩ := hm e he
        exact ⟨by simp only [List.length_cons]; omega, by omega, by omega⟩

/-! ### Unified `CoreQuery` complexity calculus (`coreT`) -/

/-- Unified query record for `verifyAdditiveCore`, supporting both word output (`Sum.inl`) and
list output (`Sum.inr`). -/
public structure CoreQuery where
  /-- Word bit-width of the simulated Word-RAM. -/
  w : ℕ
  /-- Input word list loaded into memory. -/
  input : List ℕ
  /-- Upper bound on the number of execution steps. -/
  stepBound : ℕ
  /-- Expected output specification: scalar (`Sum.inl`) or output word list (`Sum.inr`). -/
  outSpec : ℕ ⊕ List ℕ

/-- Framed tuple encoding of `CoreQuery`. -/
public enc_structure encCoreQuery : CoreQuery where
  w : encNat, input : (encList encNat), stepBound : encNat,
  outSpec : (encSum encNat (encList encNat))

/-- Paired input `(query, cert)` to `verifyAdditiveCore`. -/
public abbrev CoreIn := CoreQuery × List Bool

/-- Encoding of `CoreIn`. -/
public abbrev encCoreIn : CoreIn ↪ List Bool := encProd encCoreQuery encBits

/-- Length of the expected output list (`0` for scalar output specifications). -/
@[expose] public def outSpecLen : ℕ ⊕ List ℕ → ℕ
  | .inl _ => 0
  | .inr l => l.length

/-- Maximum encoded bit-length of expected output words in `outSpec`. -/
@[expose] public def outSpecMaxBits : ℕ ⊕ List ℕ → ℕ
  | .inl v => (encNat v).length
  | .inr l => listMax (fun x => (encNat x).length) l

/-- Combined linear problem-size parameter `|input| + outSpecLen + stepBound + 1`. -/
@[expose] public def coreN (qc : CoreQuery × List Bool) : ℕ :=
  qc.1.input.length + outSpecLen qc.1.outSpec + qc.1.stepBound + 1

/-- Per-element width/logarithmic factor for `CoreIn`. -/
@[expose] public def coreW (qc : CoreQuery × List Bool) : ℕ :=
  qc.1.w + listMax (fun x => (encNat x).length) qc.1.input + outSpecMaxBits qc.1.outSpec +
    Nat.size (coreN qc) + 1

/-- Unified quasilinear time/space budget `coreT d qc` at polylog/width exponent `d`. -/
@[expose] public def coreT (d : ℕ) (qc : CoreQuery × List Bool) : ℕ :=
  qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d + coreN qc * (coreW qc) ^ d

/-- Quasilinear `ComputableInOWithOutput` predicate on `CoreIn` at polylog/width exponent `D`. -/
public abbrev CoreComp {α : Type} (f : CoreIn → α) (encA : α ↪ List Bool) (D : ℕ) : Prop :=
  MultiTapeTM.ComputableInOWithOutput f encCoreIn encA (coreT D) (coreT D)

public theorem length_encCoreIn_le (qc : CoreIn) :
    (encProd encCoreQuery encBits qc).length ≤ 64 * coreT 2 qc := by
  rcases qc with ⟨⟨w, inp, sb, os⟩, cert⟩
  rw [length_encProd, encCoreQuery_apply, encCoreQueryFields, length_encProd, length_encProd,
    length_encProd, encBits_apply]
  dsimp only [coreT, coreN, coreW]
  set N := inp.length + outSpecLen os + sb + 1
  set W := w + listMax (fun x => (encNat x).length) inp + outSpecMaxBits os + Nat.size N + 1
  have hW_sq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
  have h1N : 1 ≤ N := by
    dsimp only [N]
    omega
  have h1W : 1 ≤ W := by
    dsimp only [W]
    omega
  have hw_len : (encNat w).length ≤ W := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_self w).trans (by dsimp only [W]; omega)
  have hsb_len : (encNat sb).length ≤ W := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size (by omega : sb ≤ N)).trans (by dsimp only [W]; omega)
  have hinp_len : (encList encNat inp).length ≤ 2 * (N * W ^ 2) :=
    (length_encList_le encNat inp fun _ hx =>
      le_listMax (f := fun a => (encNat a).length) hx).trans
      ((Nat.mul_le_mul (by dsimp only [N]; omega : inp.length ≤ N)
        (by dsimp only [W] at hW_sq ⊢; omega :
          2 * listMax (fun x => (encNat x).length) inp + 1 ≤ 2 * W ^ 2)).trans_eq (by ring))
  have hos_len : (encSum encNat (encList encNat) os).length ≤ 2 * (N * W ^ 2) + 1 := by
    have hmul : (outSpecLen os + 1) * (2 * outSpecMaxBits os + 1) ≤ 2 * (N * W ^ 2) :=
      (Nat.mul_le_mul (by dsimp only [N]; omega : outSpecLen os + 1 ≤ N)
        (by dsimp only [W] at hW_sq ⊢; omega : 2 * outSpecMaxBits os + 1 ≤ 2 * W ^ 2)).trans_eq
        (by ring)
    cases os with
    | inl v =>
      simp [outSpecLen, outSpecMaxBits] at hmul ⊢
      omega
    | inr l =>
      have hl := length_encList_le encNat l fun _ hx =>
        le_listMax (f := fun a => (encNat a).length) hx
      rw [MultiTapeTM.encSum_inr, List.length_cons]
      dsimp only [outSpecLen, outSpecMaxBits] at hmul ⊢
      nlinarith
  have hW_NW : W ≤ N * W ^ 2 := hW_sq.trans (Nat.le_mul_of_pos_left _ h1N)
  have hcert_le : cert.length ≤ cert.length * (Nat.size (w + sb + 1) + 1) ^ 2 :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have : 1 ≤ N * W ^ 2 := Nat.mul_pos h1N (Nat.pow_pos h1W)
  omega

public theorem coreT_mono_exp {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (qc : CoreIn) :
    coreT d₁ qc ≤ coreT d₂ qc :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by dsimp only [coreW]; omega) h))

public theorem coreW_pow_le {c d D x : ℕ} (hc : 1 ≤ c) (hd : d ≤ D)
    {qc : CoreIn} (hx : x ≤ c * coreW qc) : x ^ d ≤ c ^ D * (coreW qc) ^ D :=
  pow_scale_le_of_pos hc (Nat.succ_pos _) hd hx

public theorem core_mul_pow_T {cN c d D a x : ℕ} (hc : 1 ≤ c) (hd : d ≤ D)
    {qc : CoreIn} (ha : a ≤ cN * coreN qc) (hx : x ≤ c * coreW qc) :
    a * x ^ d ≤ cN * c ^ D * coreT D qc :=
  ((Nat.mul_le_mul ha (coreW_pow_le hc hd hx)).trans_eq (by ring)).trans
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

public theorem coreW_pow_le_coreT {D : ℕ} (qc : CoreIn) : (coreW qc) ^ D ≤ coreT D qc :=
  (Nat.le_mul_of_pos_left _ (by dsimp only [coreN]; omega)).trans (Nat.le_add_left _ _)

public theorem coreNW_le_coreT {D : ℕ} (hD : 1 ≤ D) (qc : CoreIn) :
    coreN qc * coreW qc ≤ coreT D qc :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)).trans (Nat.le_add_left _ _)

public theorem core_encList_le {α : Type} (encA : α ↪ List Bool) {D cN K : ℕ}
    (hD : 1 ≤ D) (hK : 1 ≤ K) {L : List α} {qc : CoreIn}
    (hl : L.length ≤ cN * coreN qc) (he : ∀ a ∈ L, (encA a).length ≤ K * coreW qc) :
    (encList encA L).length ≤ 3 * cN * K * coreT D qc := by
  have h1W : 1 ≤ coreW qc := by
    dsimp only [coreW]
    omega
  exact (((length_encList_le encA L he).trans (Nat.mul_le_mul hl
    (by nlinarith : 2 * (K * coreW qc) + 1 ≤ 3 * K * coreW qc))).trans_eq (by ring)).trans
    (Nat.mul_le_mul_left _ (coreNW_le_coreT hD qc))

public theorem coreW_pos (qc : CoreIn) : 1 ≤ coreW qc := by
  dsimp only [coreW]
  omega

public theorem coreN_pos (qc : CoreIn) : 1 ≤ coreN qc := by
  dsimp only [coreN]
  omega

public theorem core_in_le {D : ℕ} (hD : 2 ≤ D) (qc : CoreIn) :
    (encCoreIn qc).length ≤ 64 * coreT D qc :=
  (length_encCoreIn_le qc).trans (Nat.mul_le_mul_left 64 (coreT_mono_exp hD qc))

public theorem core_lift {α : Type} {encA : α ↪ List Bool} {f : CoreIn → α} {d D : ℕ} (hd : d ≤ D)
    (hf : CoreComp f encA d) : CoreComp f encA D :=
  hf.weaken_same 1 fun qc => (coreT_mono_exp hd qc).trans (by omega)

public theorem core_of_linear {α : Type} {encA : α ↪ List Bool} {f : CoreIn → α}
    (hf : MultiTapeTM.ComputableInOWithOutput f encCoreIn encA (fun qc => (encCoreIn qc).length)
      (fun qc => (encCoreIn qc).length)) {D : ℕ} (hD : 2 ≤ D) : CoreComp f encA D :=
  hf.weaken_same 64 fun qc => (core_in_le hD qc).trans (by omega)

public theorem core_const {α : Type} {encA : α ↪ List Bool} (v : α) {D : ℕ} (hD : 2 ≤ D) :
    CoreComp (fun _ : CoreIn => v) encA D :=
  core_of_linear ((MultiTapeTM.ComputableInOWithOutput.const v).weaken_same 1 fun _ => by omega) hD

public theorem core_ite {α : Type} {encA : α ↪ List Bool} {b : CoreIn → Bool}
    {f g : CoreIn → α} {D : ℕ} (hD : 2 ≤ D) (hb : CoreComp b encBool D) (hf : CoreComp f encA D)
    (hg : CoreComp g encA D) : CoreComp (fun qc => if b qc then f qc else g qc) encA D :=
  (hb.ite hf hg).weaken_same 128 fun qc => by
    have := core_in_le hD qc
    cases b qc <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem core_prod {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : CoreIn → α} {g : CoreIn → β} {D₁ D₂ : ℕ} (hD₁ : 2 ≤ D₁) (hf : CoreComp f encA D₁)
    (hg : CoreComp g encB D₂) :
    CoreComp (fun qc => (f qc, g qc)) (encProd encA encB) (max D₁ D₂) :=
  (hf.prod hg).weaken_same 128 fun qc => by
    have := coreT_mono_exp (le_max_left D₁ D₂) qc
    have := coreT_mono_exp (le_max_right D₁ D₂) qc
    have := core_in_le (hD₁.trans (le_max_left D₁ D₂)) qc
    omega

public theorem core_prod_same {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : CoreIn → α} {g : CoreIn → β} {D : ℕ} (hD : 2 ≤ D) (hf : CoreComp f encA D)
    (hg : CoreComp g encB D) : CoreComp (fun qc => (f qc, g qc)) (encProd encA encB) D := by
  simpa only [max_self] using core_prod hD hf hg

public theorem core_natLen_le_W {k : ℕ} {qc : CoreIn} (hk : k ≤ coreN qc) :
    (encNat k).length ≤ coreW qc := by
  rw [length_encNat_eq_size]
  exact (Nat.size_le_size hk).trans (by dsimp only [coreW]; omega)

public theorem core_wLen_le_W (qc : CoreIn) : (encNat qc.1.w).length ≤ coreW qc := by
  rw [length_encNat_eq_size]
  exact (Nat.size_le_self _).trans (by dsimp only [coreW]; omega)

public theorem memBlockEvents_encLen_le {base time : ℕ} {isW : Bool} {xs : List ℕ} {K : ℕ}
    {qc : CoreIn} (hb : (encNat base).length ≤ K * coreW qc)
    (ht : (encNat time).length ≤ coreW qc) (hxl : xs.length + 1 ≤ coreN qc)
    (hxm : listMax (fun a => (encNat a).length) xs ≤ coreW qc) :
    (memBlockEvents base time isW xs).length ≤ coreN qc ∧
    ∀ e ∈ memBlockEvents base time isW xs, (encMemEvent e).length ≤ (4 * K + 40) * coreW qc := by
  refine ⟨by simp [memBlockEvents]; omega, fun e he => ?_⟩
  have hlen := length_encMemEvent_le e
  unfold memBlockEvents at he
  rw [List.mem_append, List.mem_map, List.mem_singleton] at he
  have := coreW_pos qc
  have : (4 * K + 40) * coreW qc = 4 * (K * coreW qc) + 40 * coreW qc := by ring
  rcases he with ⟨⟨x, idx⟩, hzip, rfl⟩ | rfl
  · have hxm' := (le_listMax (f := fun a => (encNat a).length)
      (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hzip))).trans hxm
    have := core_natLen_le_W (k := idx) (qc := qc)
      (by have := List.snd_lt_of_mem_zipIdx hzip; omega)
    have : (encNat (base + 1 + idx)).length ≤ (encNat base).length + (encNat idx).length + 3 := by
      simp only [length_encNat_eq_size]
      have ha1 := Nat.size_add_le (base + 1) idx
      have ha2 := Nat.size_add_le base 1
      rw [show (1 : ℕ).size = 1 by decide] at ha2
      omega
    dsimp only at hxm' hlen ⊢
    omega
  · have := core_natLen_le_W (k := xs.length) (qc := qc) (by omega)
    dsimp only at hlen ⊢
    omega

public theorem core_poly_of_coreW {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : CoreIn → α} {g : α → β} {D K : ℕ} (hf : CoreComp f encA D)
    (hlen : ∀ qc, (encA (f qc)).length ≤ K * coreW qc)
    (hg : MultiTapeTM.ComputableInPolyTime g encA encB) :
    ∃ dg, CoreComp (fun qc => g (f qc)) encB (max D dg) := by
  obtain ⟨dg, _, hgDeg⟩ := hg.exists_degree
  refine ⟨dg, (hgDeg.inO.comp hf).weaken_same ((K + 1) ^ max D dg + 2) fun qc => ?_⟩
  have h1W := coreW_pos qc
  have hD := coreT_mono_exp (le_max_left D dg) qc
  have hpow := (coreW_pow_le (c := K + 1) (D := max D dg) (by omega) (le_max_right D dg)
    (by have := hlen qc; nlinarith : (encA (f qc)).length + 1 ≤ (K + 1) * coreW qc)).trans
    (Nat.mul_le_mul_left _ (coreW_pow_le_coreT qc))
  have := Nat.one_le_pow (max D dg) (K + 1) (by omega)
  nlinarith

public theorem core_streamMap_inO {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {elems : CoreIn → List α} {D cN K : ℕ} (hD : 1 ≤ D)
    (hA : CoreComp elems (encList encA) D) (f : α → β)
    (hf : MultiTapeTM.ComputableInPolyTime f encA encB)
    (hlen : ∀ qc, (elems qc).length + 1 ≤ cN * coreN qc)
    (hel : ∀ qc a, a ∈ elems qc → (encA a).length ≤ K * coreW qc) :
    ∃ dm, CoreComp (fun qc => (elems qc).map f) (encList encB) (max D dm) := by
  obtain ⟨dm, hm⟩ := MultiTapeTM.ComputableInOWithOutput.streamMap hf
  let D1 := max D dm
  refine ⟨dm, (hm.comp hA).weaken_same (cN * (K + 1) ^ D1 + 3 * cN * (K + 1) + 4) fun qc => ?_⟩
  have hT : coreT D qc ≤ coreT D1 qc := coreT_mono_exp (le_max_left D dm) qc
  have h1W := coreW_pos qc
  have hmax := listMax_le (hel qc)
  have hmul := core_mul_pow_T (cN := cN) (c := K + 1) (D := D1) (by omega) (le_max_right D dm)
    (hlen qc) (by nlinarith : listMax (fun a => (encA a).length) (elems qc) + 1 ≤
      (K + 1) * coreW qc)
  have henc := core_encList_le encA (D := D1) (cN := cN) (K := K + 1) (by omega) (Nat.succ_pos K)
    (by have := hlen qc; omega)
    fun a ha => (hel qc a ha).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
  have hsp : (cN * (K + 1) ^ D1 + 3 * cN * (K + 1) + 4) * (coreT D1 qc + 1) =
      cN * (K + 1) ^ D1 * coreT D1 qc + 3 * cN * (K + 1) * coreT D1 qc + 4 * coreT D1 qc +
        (cN * (K + 1) ^ D1 + 3 * cN * (K + 1) + 4) := by ring
  dsimp only [D1] at hT hmul henc hsp ⊢
  omega

private theorem core_stream_pow_bounds {qc : CoreIn} {cN c D df m x : ℕ}
    (hcN : 1 ≤ cN) (hc : 1 ≤ c) (hdf : df ≤ D)
    (hm : m ≤ cN * coreN qc) (hx : x ≤ c * coreW qc) :
    m * x ^ df ≤ cN * c ^ D * coreT D qc ∧ x ^ df ≤ cN * c ^ D * coreT D qc :=
  ⟨core_mul_pow_T hc hdf hm hx,
   ((coreW_pow_le hc hdf hx).trans (Nat.mul_le_mul_left _ (coreW_pow_le_coreT qc))).trans
     (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hcN))⟩

public theorem core_streamFold {α σ β : Type} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {encB : β ↪ List Bool} {init : CoreIn → σ} {elems : CoreIn → List α} {D cN K cB : ℕ}
    (hD : 2 ≤ D) (hS : CoreComp init encS D)
    (hA : CoreComp elems (encList encA) D) (next : σ × α → σ) (emit : σ × α → List β)
    (hnext : MultiTapeTM.ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : MultiTapeTM.ComputableInPolyTime emit (encProd encS encA) (encList encB))
    (g : CoreIn → List β)
    (hg : ∀ qc, g qc = streamRun next emit (init qc) (elems qc))
    (hlen : ∀ qc, (elems qc).length + 1 ≤ cN * coreN qc) (hst : ∀ qc j, j ≤ (elems qc).length →
      (encS (streamState (init qc) next (elems qc) j)).length ≤ K * coreW qc)
    (hel : ∀ qc a, a ∈ elems qc → (encA a).length ≤ K * coreW qc)
    (hout : ∀ qc, (encList encB (g qc)).length ≤ cB * (coreN qc * coreW qc)) :
    ∃ df, CoreComp g (encList encB) (max D df) := by
  have hcN : 1 ≤ cN := by
    have h0 := hlen (⟨0, [], 0, .inl 0⟩, [])
    rcases Nat.eq_zero_or_pos cN with rfl | h
    · simp at h0
    · exact h
  obtain ⟨df, hsf⟩ := MultiTapeTM.ComputableInOWithOutput.streamFold (encA := encA) (encS := encS)
    (encB := encB) (encIn := encProd encS (encList encA)) Prod.fst Prod.snd (fun _ => rfl)
    hnext hemit
    (g := fun r : σ × List α => streamRun next emit r.1 r.2)
    (fun r => streamRun_streamEmit encB next emit r.1 r.2)
    (lMax := fun r => (encS r.1).length + listMax (fun a => (encA a).length) r.2 +
      listMax (fun j => (encS (streamState r.1 next r.2 j)).length) (List.range (r.2.length + 1)))
    (B := fun r => (encList encB (streamRun next emit r.1 r.2)).length) 1
    (fun r j hj => (le_listMax (f := fun k => (encS (streamState r.1 next r.2 k)).length)
      (List.mem_range.mpr (by omega : j < r.2.length + 1))).trans (by omega))
    (fun r j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)
      omega)
    ⟨1, fun _ => by omega⟩
  let D' := max D df
  let M := cN * (3 * K + 1) ^ D' + 3 * cN * (K + 1) + 3 * K + cB + 8
  suffices hbd : ∀ qc, _ ∧ _ from
    ⟨df, ((hsf.comp (core_prod_same hD hS hA)).of_enc_eq (g := g)
      fun qc => congrArg (encList encB) (hg qc)).weaken
      ⟨M, fun qc => (hbd qc).1⟩ ⟨M, fun qc => (hbd qc).2⟩⟩
  intro qc
  dsimp only [Function.comp_apply, D', M]
  have hD' : 2 ≤ max D df := hD.trans (le_max_left _ _)
  have hT := coreT_mono_exp (le_max_left D df) qc
  have h1W := coreW_pos qc
  have h1N := coreN_pos qc
  have hs0 : (encS (init qc)).length ≤ K * coreW qc := by
    simpa only [streamState, List.take_zero, List.foldl_nil] using hst qc 0 (Nat.zero_le _)
  have hmaxA := listMax_le (hel qc)
  have hmaxS : listMax (fun j => (encS (streamState (init qc) next (elems qc) j)).length)
      (List.range ((elems qc).length + 1)) ≤ K * coreW qc :=
    listMax_le fun j hj => hst qc j (by have := List.mem_range.mp hj; omega)
  have hsum : (encS (init qc)).length + listMax (fun a => (encA a).length) (elems qc) +
      listMax (fun j => (encS (streamState (init qc) next (elems qc) j)).length)
        (List.range ((elems qc).length + 1)) + 1 ≤ (3 * K + 1) * coreW qc := by nlinarith
  have hNW := coreNW_le_coreT (D := max D df) (by omega) qc
  obtain ⟨hmul, hpow_cN⟩ := core_stream_pow_bounds hcN (by omega) (le_max_right D df)
    (hlen qc) hsum
  have hpair : (encProd encS (encList encA) (init qc, elems qc)).length ≤
      (3 * cN * (K + 1) + 3 * K + 2) * coreT (max D df) qc := by
    rw [length_encProd]
    dsimp only
    have h1 := core_encList_le encA (D := max D df) (cN := cN) (K := K + 1) (by omega)
      (Nat.succ_pos K) (by have := hlen qc; omega)
      fun a ha => (hel qc a ha).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
    have h2 := (by nlinarith : 2 * (K * coreW qc) + 1 ≤ (3 * K + 2) * (coreN qc * coreW qc)).trans
      (Nat.mul_le_mul_left _ hNW)
    have : (3 * cN * (K + 1) + 3 * K + 2) * coreT (max D df) qc =
        3 * cN * (K + 1) * coreT (max D df) qc + (3 * K + 2) * coreT (max D df) qc := by ring
    omega
  have hB : (encList encB (streamRun next emit (init qc) (elems qc))).length ≤
      cB * coreT (max D df) qc := by
    rw [← hg qc]
    exact (hout qc).trans (Nat.mul_le_mul_left cB hNW)
  have hsp : (cN * (3 * K + 1) ^ max D df + 3 * cN * (K + 1) + 3 * K + cB + 8) *
      (coreT (max D df) qc + 1) =
      cN * (3 * K + 1) ^ max D df * coreT (max D df) qc +
        (3 * cN * (K + 1) + 3 * K + 2) * coreT (max D df) qc + cB * coreT (max D df) qc +
        6 * coreT (max D df) qc +
        (cN * (3 * K + 1) ^ max D df + 3 * cN * (K + 1) + 3 * K + cB + 8) := by ring
  exact ⟨by omega, by omega⟩

/-- Single-pass `foldl` + `finish` in `CoreComp`, derived directly from
`ComputableInOWithOutput.streamFold_pair_final` without sentinel wrapping. -/
public theorem core_foldl_finish {α σ β : Type} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {encB : β ↪ List Bool} {init : CoreIn → σ} {elems : CoreIn → List α} {D cN K : ℕ}
    (hD : 2 ≤ D)
    (hS : CoreComp init encS D) (hA : CoreComp elems (encList encA) D)
    (step : σ × α → σ) (finish : σ → β)
    (hstep : MultiTapeTM.ComputableInPolyTime step (encProd encS encA) encS)
    (hfin : MultiTapeTM.ComputableInPolyTime finish encS encB)
    (hlen : ∀ qc, (elems qc).length + 1 ≤ cN * coreN qc) (hst : ∀ qc j, j ≤ (elems qc).length →
      (encS (streamState (init qc) step (elems qc) j)).length ≤ K * coreW qc)
    (hel : ∀ qc a, a ∈ elems qc → (encA a).length ≤ K * coreW qc) :
    ∃ df, CoreComp (fun qc => finish ((elems qc).foldl (fun s a => step (s, a)) (init qc)))
      encB (max D df) := by
  have hcN : 1 ≤ cN := by
    have h0 := hlen (⟨0, [], 0, .inl 0⟩, [])
    rcases Nat.eq_zero_or_pos cN with rfl | h
    · simp at h0
    · exact h
  obtain ⟨df, hsf⟩ := MultiTapeTM.ComputableInOWithOutput.streamFold_pair_final
    (lMax := fun p : σ × List α =>
      listMax (fun j => (encS (streamState p.1 step p.2 j)).length) (List.range (p.2.length + 1)) +
        listMax (fun a => (encA a).length) p.2)
    hstep hfin
    (fun p j hj => (le_listMax (f := fun k => (encS (streamState p.1 step p.2 k)).length)
      (List.mem_range.mpr (by omega : j < p.2.length + 1))).trans (Nat.le_add_right _ _))
    (fun p j hj => (le_listMax (f := fun a => (encA a).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  let D' := max D df
  let M := cN * (2 * K + 1) ^ D' + 4
  suffices hbd : ∀ qc, _ ∧ _ from
    ⟨df, (hsf.comp (core_prod_same hD hS hA)).weaken
      ⟨M, fun qc => (hbd qc).1⟩ ⟨M, fun qc => (hbd qc).2⟩⟩
  intro qc
  dsimp only [Function.comp_apply, D', M]
  have hT := coreT_mono_exp (le_max_left D df) qc
  have h1W := coreW_pos qc
  have hmaxA := listMax_le (hel qc)
  have hmaxS : listMax (fun j => (encS (streamState (init qc) step (elems qc) j)).length)
      (List.range ((elems qc).length + 1)) ≤ K * coreW qc :=
    listMax_le fun j hj => hst qc j (by have := List.mem_range.mp hj; omega)
  have hsum : listMax (fun j => (encS (streamState (init qc) step (elems qc) j)).length)
      (List.range ((elems qc).length + 1)) +
      listMax (fun a => (encA a).length) (elems qc) + 1 ≤ (2 * K + 1) * coreW qc := by nlinarith
  obtain ⟨hmul, hpow⟩ := core_stream_pow_bounds hcN (by omega)
    (le_max_right D df) (hlen qc) hsum
  have hsp : (cN * (2 * K + 1) ^ max D df + 4) * (coreT (max D df) qc + 1) =
      cN * (2 * K + 1) ^ max D df * coreT (max D df) qc + 4 * coreT (max D df) qc +
        (cN * (2 * K + 1) ^ max D df + 4) := by ring
  exact ⟨by omega, by omega⟩

public theorem core_listLength {α : Type} {encA : α ↪ List Bool}
    {elems : CoreIn → List α} {D K : ℕ} (hD : 2 ≤ D)
    (hA : CoreComp elems (encList encA) D) (hlen : ∀ qc, (elems qc).length + 1 ≤ coreN qc)
    (hel : ∀ qc a, a ∈ elems qc → (encA a).length ≤ K * coreW qc) :
    ∃ dl, CoreComp (fun qc => (elems qc).length) encNat (max D dl) := by
  obtain ⟨dl, h⟩ := core_foldl_finish (cN := 1) (K := K + 1) hD
    (core_const (0 : ℕ) hD) hA (fun q : ℕ × α => q.1 + 1) id
    (by open MultiTapeTM.ComputableInPolyTime in exact binary_add' (fst encNat encA) (const 1))
    MultiTapeTM.ComputableInPolyTime.id' (fun qc => by simpa using hlen qc)
    (fun qc j _ => by
      rw [streamState, List.foldl_add_one, Nat.zero_add]
      exact (core_natLen_le_W (qc := qc) (by rw [List.length_take]; have := hlen qc; omega)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)))
    (fun qc a ha => (hel qc a ha).trans (Nat.mul_le_mul_right _ (Nat.le_succ K)))
  exact ⟨dl, h.of_enc_eq fun qc =>
    congrArg encNat (by dsimp only [id]; rw [List.foldl_add_one, Nat.zero_add])⟩

public theorem core_memBlock_inO {base time : CoreIn → ℕ} {isW : Bool} {xs : CoreIn → List ℕ}
    {D K : ℕ} (hD : 2 ≤ D) (hbase : CoreComp base encNat D)
    (htime : CoreComp time encNat D) (hxs : CoreComp xs (encList encNat) D)
    (hxlen : CoreComp (fun qc => (xs qc).length) encNat D)
    (hb_len : ∀ qc, (encNat (base qc)).length ≤ K * coreW qc)
    (ht_len : ∀ qc, (encNat (time qc)).length ≤ coreW qc)
    (hx_len : ∀ qc, (xs qc).length + 1 ≤ coreN qc)
    (hx_max : ∀ qc, listMax (fun a => (encNat a).length) (xs qc) ≤ coreW qc) :
    ∃ dmb, CoreComp (fun qc => memBlockEvents (base qc) (time qc) isW (xs qc))
      (encList encMemEvent) (max D dmb) := by
  let next : BlockEvState × ℕ → BlockEvState := fun q => { q.1 with idx := q.1.idx + 1 }
  let emit : BlockEvState × ℕ → List MemEvent := fun q =>
    [⟨q.1.base + 1 + q.1.idx, q.1.time, q.1.isWrite, q.2⟩]
  have hnext : TMPoly next (encProd encBlockEvState encNat) encBlockEvState := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst encBlockEvState encNat
    exact encBlockEvState_mk_polyTime (encBlockEvState_base_polyTime hst)
      (encBlockEvState_time_polyTime hst) (encBlockEvState_isWrite_polyTime hst)
      (binary_add' (encBlockEvState_idx_polyTime hst) (const 1))
  have hemit : TMPoly emit (encProd encBlockEvState encNat) (encList encMemEvent) := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst encBlockEvState encNat
    exact (encMemEvent_mk_polyTime (binary_add' (binary_add' (encBlockEvState_base_polyTime hst)
      (const 1)) (encBlockEvState_idx_polyTime hst)) (encBlockEvState_time_polyTime hst)
      (encBlockEvState_isWrite_polyTime hst) (snd encBlockEvState encNat)).cons' (const [])
  have hg : ∀ (st : BlockEvState) (L : List ℕ),
      (L.zipIdx st.idx).map (fun p => ⟨st.base + 1 + p.2, st.time, st.isWrite, p.1⟩) =
        streamRun next emit st L := by
    intro st L
    induction L generalizing st with
    | nil => rfl
    | cons x t ih =>
      simp only [List.zipIdx_cons, List.map_cons, streamRun, emit, next, List.singleton_append]
      exact congrArg _ (ih { st with idx := st.idx + 1 })
  have hinit : CoreComp (fun qc => (⟨base qc, time qc, isW, 0⟩ : BlockEvState)) encBlockEvState D :=
    (encBlockEvState_mk_inO hbase htime (core_const isW hD) (core_const 0 hD)).weaken_same 128
      fun qc => by have := core_in_le hD qc; omega
  obtain ⟨dmb, hbody⟩ := core_streamFold (cN := 1) (K := 4 * K + 24) (cB := 16 * K + 128) hD
    hinit hxs next emit hnext hemit
    (fun qc => ((xs qc).zipIdx 0).map fun p => ⟨base qc + 1 + p.2, time qc, isW, p.1⟩)
    (fun qc => hg ⟨base qc, time qc, isW, 0⟩ (xs qc)) (fun qc => by simpa using hx_len qc)
    (fun qc j _ => by
      let s0 : BlockEvState := ⟨base qc, time qc, isW, 0⟩
      obtain ⟨hb, ht, hw, hi⟩ := streamState_inv_exact
        (P := fun s k => s.base = base qc ∧ s.time = time qc ∧ s.isWrite = isW ∧ s.idx ≤ k)
        (Q := fun _ => True) (next := next) (s := s0) (xs := xs qc)
        ⟨rfl, rfl, rfl, le_rfl⟩ (fun _ _ => trivial)
        (fun s _ _ ⟨h1, h2, h3, h4⟩ _ => by dsimp only [next]; exact ⟨h1, h2, h3, by omega⟩) j
      rw [encBlockEvState_apply, encBlockEvStateFields, length_encProd, length_encProd,
        length_encProd, hb, ht, hw]
      have := encBool_length_le_two isW
      have := hb_len qc
      have := ht_len qc
      have := core_natLen_le_W (qc := qc)
        ((hi.trans (Nat.min_le_right _ _)).trans ((Nat.le_succ _).trans (hx_len qc)))
      have := coreW_pos qc
      dsimp only
      nlinarith)
    (fun qc a ha => ((le_listMax (f := fun x => (encNat x).length) ha).trans (hx_max qc)).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
    (fun qc => by
      obtain ⟨_, he⟩ := memBlockEvents_encLen_le (isW := isW) (hb_len qc) (ht_len qc)
        (hx_len qc) (hx_max qc)
      have := coreW_pos qc
      exact ((length_encList_le encMemEvent _ fun e hm => he e (List.mem_append_left _ hm)).trans
        (Nat.mul_le_mul (by simp; have := hx_len qc; omega :
            (((xs qc).zipIdx 0).map fun p =>
              (⟨base qc + 1 + p.2, time qc, isW, p.1⟩ : MemEvent)).length ≤ coreN qc)
          (by nlinarith : 2 * ((4 * K + 40) * coreW qc) + 1 ≤ (16 * K + 128) * coreW qc))).trans_eq
        (by ring))
  have hhdEv : CoreComp (fun qc => (⟨base qc, time qc, isW, (xs qc).length⟩ : MemEvent))
      encMemEvent D :=
    (encMemEvent_mk_inO hbase htime (core_const isW hD) hxlen).weaken_same 256
      fun qc => by have := core_in_le hD qc; omega
  obtain ⟨dhd, hhd⟩ := core_poly_of_coreW hhdEv (K := 4 * K + 40)
    (fun qc => (memBlockEvents_encLen_le (isW := isW) (hb_len qc) (ht_len qc) (hx_len qc)
      (hx_max qc)).2 _ (List.mem_append_right _ (List.mem_singleton_self _)))
    (MultiTapeTM.ComputableInPolyTime.id'.cons' (MultiTapeTM.ComputableInPolyTime.const []))
  exact ⟨max dmb dhd, ((core_lift (D := max D (max dmb dhd)) (by omega) hbody).append
    (core_lift (D := max D (max dmb dhd)) (by omega) hhd) fun _ => encList_append _ _ _).weaken_same
    4 fun _ => by omega⟩

/-! ### Prefilter, safe snapshot decoding, and trace checking in `CoreComp` -/

/-- Prefilter predicate applied to the undelimited certificate payload of `qc`. -/
@[expose] public def corePrePred {r : ℕ} (p : Program .additive r) (qc : CoreIn) : Bool :=
  prefilterFrames (additiveTraceSnapBound p.length r qc.1.w) qc.1.stepBound (undelimit qc.2)

/-- Decoded snapshot list when `corePrePred p qc` holds, and `[]` otherwise. -/
@[expose] public def coreSafeSnaps {r : ℕ} (p : Program .additive r) (qc : CoreIn) :
    List (TraceSnap r) :=
  if corePrePred p qc then (frames (undelimit qc.2)).map (decodeTraceSnap r) else []

/-- Halting output register value computed by `checkTraceAndHalt` on `coreSafeSnaps p qc`. -/
@[expose] public def coreHaltFn {r : ℕ} (p : Program .additive r) (qc : CoreIn) : Option ℕ :=
  checkTraceAndHalt p qc.1.w qc.1.stepBound (coreSafeSnaps p qc)

/-- Constant factor bounding encoded decoded-snapshot lengths in multiples of `coreW`. -/
@[expose] public def coreKsnap (pLen r : ℕ) : ℕ :=
  (2 * r + 2) * (2 * Nat.size pLen + 2 * r + 8) + r + 1

private theorem core_prePred_inO {r : ℕ} (p : Program .additive r) :
    ∃ Dpf : ℕ, 2 ≤ Dpf ∧ CoreComp (corePrePred p) encBool Dpf := by
  have hq := MultiTapeTM.ComputableInOWithOutput.fst encCoreQuery encBits
  have hw0 := encCoreQuery_w_inO.comp_linear hq
  have hsb0 := encCoreQuery_stepBound_inO.comp_linear hq
  have hraw := (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl).inO_one.comp_linear (MultiTapeTM.ComputableInOWithOutput.snd encCoreQuery encBits)
  have hmsbP : TMPoly (additiveTraceSnapBound p.length r) encNat encNat := by
    open MultiTapeTM.ComputableInPolyTime in
    unfold additiveTraceSnapBound
    exact binary_add' (binary_add' (const (2 * Nat.size p.length))
      (binary_mul' (const r) (binary_add' (binary_mul' (const 2) id') (const 1)))) (const 4)
  obtain ⟨dmsb, _, hmsbDeg⟩ := hmsbP.exists_degree
  obtain ⟨dpf, hpf⟩ := computableInO_prefilterFrames
  let Dpf := max (max dmsb dpf) 2
  have hDpf2 : 2 ≤ Dpf := le_max_right _ _
  let Cmsb := 2 * Nat.size p.length + 2 * r + 8
  let Kh := 2 * (Nat.size Cmsb + 4)
  let Kpf := 2 * Kh
  refine ⟨Dpf, hDpf2, ((hpf.comp
    (((hmsbDeg.inO.comp hw0).prod hsb0).prod hraw)).of_enc_eq fun _ => rfl).weaken_same
    (32 * Kpf ^ Dpf + 512) fun qc => ?_⟩
  dsimp only [Function.comp_apply]
  set S := Nat.size (qc.1.w + qc.1.stepBound + 1)
  set mb := additiveTraceSnapBound p.length r qc.1.w
  have hmsz : mb.size ≤ S + Nat.size Cmsb + 2 := by
    have h1 := (Nat.size_le_size (by dsimp only [mb, additiveTraceSnapBound, Cmsb]; nlinarith :
      mb ≤ Cmsb * (qc.1.w + 1))).trans (Nat.size_mul_le _ _)
    have h2 : Nat.size (qc.1.w + 1) ≤ S := Nat.size_le_size (by omega)
    omega
  have hsbsz : qc.1.stepBound.size ≤ S := Nat.size_le_size (by omega)
  have hlen_w : (encNat qc.1.w).length + 1 ≤ S + 1 := by
    rw [length_encNat_eq_size]
    exact Nat.add_le_add_right (Nat.size_le_size (by omega)) 1
  have hpart : (S + 1) ^ Dpf ≤ 2 ^ Dpf * coreT Dpf qc :=
    (coreW_pow_le (c := 2) (D := Dpf) (by decide) le_rfl (by
      dsimp only [S, coreW, coreN]
      have h1 := Nat.size_add_le qc.1.w (qc.1.stepBound + 1)
      rw [← Nat.add_assoc] at h1
      have := Nat.size_le_self qc.1.w
      have := Nat.size_le_size (by omega : qc.1.stepBound + 1 ≤
        qc.1.input.length + outSpecLen qc.1.outSpec + qc.1.stepBound + 1)
      omega)).trans (Nat.mul_le_mul_left _ (coreW_pow_le_coreT qc))
  have h2K : Kh ^ Dpf * 2 ^ Dpf = Kpf ^ Dpf := by rw [← Nat.mul_pow, Nat.mul_comm]
  have hpow_pf : (mb.size + qc.1.stepBound.size + 1) ^ dpf ≤ Kh ^ Dpf * (S + 1) ^ Dpf :=
    pow_scale_le_of_pos (c := Kh) (D := Dpf) (y := S + 1) (by dsimp only [Kh]; omega)
      (Nat.succ_pos S) ((le_max_right dmsb dpf).trans (le_max_left _ _))
      (by dsimp only [Kh]; nlinarith)
  have hqct : qc.2.length * (S + 1) ^ Dpf ≤ coreT Dpf qc := Nat.le_add_right _ _
  have hpf_mul : ((undelimit qc.2).length + 1) * (mb.size + qc.1.stepBound.size + 1) ^ dpf ≤
      2 * (Kpf ^ Dpf * coreT Dpf qc) := by
    have hK_ge := Nat.mul_le_mul_right (coreT Dpf qc)
      (Nat.pow_le_pow_left (by dsimp only [Kpf]; omega : Kh ≤ Kpf) Dpf)
    have h1 := (Nat.mul_le_mul (Nat.add_le_add_right (length_undelimit_le qc.2) 1) hpow_pf).trans_eq
      (by ring : (qc.2.length + 1) * (Kh ^ Dpf * (S + 1) ^ Dpf) =
        Kh ^ Dpf * (qc.2.length * (S + 1) ^ Dpf) + Kh ^ Dpf * (S + 1) ^ Dpf)
    have h2 := Nat.mul_le_mul_left (Kh ^ Dpf) hqct
    have h3 := (Nat.mul_le_mul_left (Kh ^ Dpf) hpart).trans_eq (by rw [← Nat.mul_assoc, h2K])
    omega
  have hmsb_t : ((encNat qc.1.w).length + 1) ^ dmsb ≤ Kpf ^ Dpf * coreT Dpf qc :=
    ((Nat.pow_le_pow_left hlen_w dmsb).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      ((le_max_left dmsb dpf).trans (le_max_left _ _)))).trans
      (hpart.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by dsimp only [Kpf, Kh]; omega) _)))
  have hpair_len : (encProd (encProd encNat encNat) encBits
      ((mb, qc.1.stepBound), undelimit qc.2)).length ≤
      8 * (Kpf ^ Dpf * coreT Dpf qc) + 128 * coreT Dpf qc := by
    rw [length_encProd, length_encProd, encBits_apply, length_encNat_eq_size, length_encNat_eq_size]
    dsimp only
    have hin := core_in_le hDpf2 qc
    have hraw_le : (undelimit qc.2).length ≤ (encCoreIn qc).length := by
      have := length_undelimit_le qc.2
      rw [encCoreIn, length_encProd, encBits_apply]
      omega
    have h1 : mb.size + qc.1.stepBound.size + 1 ≤ Kpf ^ Dpf * coreT Dpf qc := by
      have hKh := (by dsimp only [Kh]; nlinarith : mb.size + qc.1.stepBound.size + 1 ≤ Kh * (S + 1))
      have hle := Nat.mul_le_mul (Nat.le_self_pow (by omega : Dpf ≠ 0) Kh)
        (Nat.le_self_pow (by omega : Dpf ≠ 0) (S + 1))
      exact (hKh.trans hle).trans ((Nat.mul_le_mul_left _ hpart).trans_eq
        (by rw [← Nat.mul_assoc, h2K]))
    omega
  have hin_le := core_in_le hDpf2 qc
  have hsp : (32 * Kpf ^ Dpf + 512) * (coreT Dpf qc + 1) =
      32 * (Kpf ^ Dpf * coreT Dpf qc) + 512 * coreT Dpf qc + 32 * Kpf ^ Dpf + 512 := by ring
  dsimp only [encCoreIn] at hin_le ⊢
  rw [encBits_apply]
  omega

private theorem stepCheckStep_polyTime {r : ℕ} (p : Program .additive r) :
    TMPoly (fun q : StepCheckState r × TraceSnap r => stepCheckStep p q.1 q.2)
      (encProd (encStepCheckState r) (encTraceSnap r)) (encStepCheckState r) := by
  open MultiTapeTM.ComputableInPolyTime in
  have hst := fst (encStepCheckState r) (encTraceSnap r)
  have hcur := snd (encStepCheckState r) (encTraceSnap r)
  have hw := encStepCheckState_w_polyTime r hst
  have hsb := encStepCheckState_stepBound_polyTime r hst
  have hok := encStepCheckState_ok_polyTime r hst
  have hstart := encStepCheckState_started_polyTime r hst
  have hidx := encStepCheckState_stepIdx_polyTime r hst
  have hprev := encStepCheckState_prev_polyTime r hst
  have hbr_init := encStepCheckState_mk_polyTime r hw hsb (bool_and' hok
    (bool_and' (bool_and' (decide_eq' (encTraceSnap_pc_polyTime r hcur) (const 0))
      (decide_eq' (encTraceSnap_regs_polyTime r hcur) (const (fun _ => 0))))
      (binary_lt' (const 0) hsb))) (const true) (const 0) hcur
  have hbr_step := (binary_lt' (binary_add' hidx (const 1)) hsb).ite'
    (encStepCheckState_mk_polyTime r hw hsb
      (bool_and' hok ((checkInstrAt_polyTime 0 p).comp (hw.prod (hprev.prod hcur))))
      hstart (binary_add' hidx (const 1)) hcur)
    (encStepCheckState_mk_polyTime r hw hsb (const false) hstart hidx hcur)
  exact ((bool_not.comp hstart).ite' hbr_init hbr_step).of_enc_eq
    fun ⟨⟨w, sb, ok, started, idx, prev⟩, cur⟩ => congrArg (encStepCheckState r) (by
      simp only [stepCheckStep]
      cases started
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : idx + 1 < sb <;> simp [h2])

private theorem core_safeSnaps_inO {r : ℕ} (p : Program .additive r) :
    ∃ Dsn : ℕ, 2 ≤ Dsn ∧
      CoreComp (corePrePred p) encBool Dsn ∧
      CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dsn ∧
      (∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound) ∧
      (∀ qc, ∀ s ∈ coreSafeSnaps p qc,
        (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc) := by
  have hraw := (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl).inO_one.comp_linear (MultiTapeTM.ComputableInOWithOutput.snd encCoreQuery encBits)
  obtain ⟨Dpf, _, hpfW⟩ := core_prePred_inO p
  let Cmsb := 2 * Nat.size p.length + 2 * r + 8
  have hsafeSnaps_len : ∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound := fun qc => by
    unfold coreSafeSnaps
    split_ifs with h
    · rw [List.length_map]
      exact (prefilterFrames_sound h).1
    · exact Nat.zero_le _
  have hsafeSnaps_elem : ∀ qc, ∀ s ∈ coreSafeSnaps p qc,
      (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc := by
    intro qc s hs
    unfold coreSafeSnaps at hs
    split_ifs at hs with h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      have := (prefilterFrames_sound h).2 u hu
      have := length_encTraceSnap_decode_le r u
      have : additiveTraceSnapBound p.length r qc.1.w ≤ Cmsb * coreW qc := by
        dsimp only [additiveTraceSnapBound, Cmsb, coreW]
        nlinarith
      have : 1 ≤ coreW qc := by
        dsimp only [coreW]
        omega
      dsimp only [coreKsnap, Cmsb] at *
      nlinarith
    · simp at hs
  obtain ⟨ddec, hdecMap⟩ :=
    MultiTapeTM.ComputableInOWithOutput.streamMap (decodeTraceSnap_polyTime r)
  let Dsn := max Dpf (max ddec 2)
  have hDsn2 : 2 ≤ Dsn := le_trans (le_max_right ddec 2) (le_max_right _ _)
  have hsafeSnapsW : CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dsn := by
    refine (hpfW.ite (hdecMap.comp (computableInDegree_frames.inO_one.comp_linear hraw))
      (MultiTapeTM.ComputableInOWithOutput.const [])).weaken_same (128 * (Cmsb + 2) ^ Dsn + 128)
        fun qc => ?_
    have hin_le := core_in_le hDsn2 qc
    dsimp only [encCoreIn] at hin_le ⊢
    have hpf_le : coreT Dpf qc ≤ coreT Dsn qc := coreT_mono_exp (le_max_left Dpf (max ddec 2)) qc
    have hsp : (128 * (Cmsb + 2) ^ Dsn + 128) * (coreT Dsn qc + 1) =
        128 * ((Cmsb + 2) ^ Dsn * coreT Dsn qc) + 128 * coreT Dsn qc +
          128 * (Cmsb + 2) ^ Dsn + 128 := by ring
    split_ifs with h
    · obtain ⟨hfr_len, hfr_el⟩ := prefilterFrames_sound h
      have hab : additiveTraceSnapBound p.length r qc.1.w ≤ Cmsb * coreW qc := by
        dsimp only [additiveTraceSnapBound, Cmsb, coreW]
        nlinarith
      have hfr_max := listMax_le (f := fun a : List Bool => (encBits a).length)
        fun u hu => (hfr_el u hu).trans hab
      have := coreW_pos qc
      have hfrN : (frames (undelimit qc.2)).length + 1 ≤ 1 * coreN qc := by
        dsimp only [coreN]
        omega
      have hmul_dec := core_mul_pow_T (cN := 1) (c := Cmsb + 2) (D := Dsn) (by omega)
        ((le_max_left ddec 2).trans (le_max_right _ _)) hfrN
        (by nlinarith : listMax (fun a : List Bool => (encBits a).length)
          (frames (undelimit qc.2)) + 1 ≤ (Cmsb + 2) * coreW qc)
      have hfr_enc : (encList encBits (frames (undelimit qc.2))).length ≤
          3 * ((Cmsb + 2) ^ Dsn * coreT Dsn qc) := by
        have h1 := core_encList_le encBits (D := Dsn) (cN := 1) (K := Cmsb) (by omega)
          (by dsimp only [Cmsb]; omega) (by omega : (frames (undelimit qc.2)).length ≤ 1 * coreN qc)
          fun u hu => (hfr_el u hu).trans hab
        have hC := (by omega : Cmsb ≤ Cmsb + 2).trans (Nat.le_self_pow (by omega : Dsn ≠ 0) _)
        have h2 := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (coreT Dsn qc) hC)
        rw [Nat.mul_one] at h1
        exact h1.trans (by simpa only [Nat.mul_assoc] using h2)
      simp only [encBits_apply, one_mul, Function.comp_apply] at hmul_dec hfr_enc ⊢
      omega
    · omega
  exact ⟨Dsn, hDsn2, core_lift (le_max_left Dpf _) hpfW, hsafeSnapsW, hsafeSnaps_len,
    hsafeSnaps_elem⟩

/-- Combined quasilinear bounds for prefilter, decoded snapshot list, and trace checking. -/
public theorem core_pre_snaps_halt {r : ℕ} (p : Program .additive r) : ∃ Dct : ℕ, 2 ≤ Dct ∧
      CoreComp (corePrePred p) encBool Dct ∧
      CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dct ∧
      CoreComp (coreHaltFn p) (encOption encNat) Dct ∧
      (∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound) ∧
      (∀ qc, ∀ s ∈ coreSafeSnaps p qc,
        (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc) ∧
      (∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
        (coreKsnap p.length r + 1) * coreW qc) := by
  have hq := MultiTapeTM.ComputableInOWithOutput.fst encCoreQuery encBits
  have hw0 := encCoreQuery_w_inO.comp_linear hq
  have hsb0 := encCoreQuery_stepBound_inO.comp_linear hq
  obtain ⟨Dsn, hDsn2, hpfW, hsafeSnapsW, hsafeSnaps_len, hsafeSnaps_elem⟩ := core_safeSnaps_inO p
  have hst_inv : ∀ (qc : CoreIn) (j : ℕ),
      let s0 : StepCheckState r := ⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩
      let res := streamState s0 (fun q => stepCheckStep p q.1 q.2) (coreSafeSnaps p qc) j
      res.w = qc.1.w ∧ res.stepBound = qc.1.stepBound ∧ res.stepIdx ≤ qc.1.stepBound ∧
      (res.prev = zeroSnap r ∨ res.prev ∈ coreSafeSnaps p qc) := fun qc j => by
    exact streamState_inv_exact
      (P := fun (s : StepCheckState r) (_ : ℕ) => s.w = qc.1.w ∧ s.stepBound = qc.1.stepBound ∧
        s.stepIdx ≤ qc.1.stepBound ∧ (s.prev = zeroSnap r ∨ s.prev ∈ coreSafeSnaps p qc))
      (Q := fun a => a ∈ coreSafeSnaps p qc) (next := fun q => stepCheckStep p q.1 q.2)
      (s := ⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩) (xs := coreSafeSnaps p qc)
      ⟨rfl, rfl, Nat.zero_le _, Or.inl rfl⟩ (fun _ ha => ha)
      (fun s cur _ ⟨hw, hsb, hi, _⟩ hcur => by
        simp only [stepCheckStep]
        split_ifs with _ h2
        · exact ⟨hw, hsb, Nat.zero_le _, Or.inr hcur⟩
        · exact ⟨hw, hsb, hsb ▸ h2.le, Or.inr hcur⟩
        · exact ⟨hw, hsb, hi, Or.inr hcur⟩) j
  have hprev_len : ∀ (qc : CoreIn) (s : TraceSnap r),
      s = zeroSnap r ∨ s ∈ coreSafeSnaps p qc →
      (encTraceSnap r s).length ≤ (coreKsnap p.length r + r + 4) * coreW qc := fun qc _ hp => by
    have := coreW_pos qc
    exact hp.elim (fun h => by rw [h]; have := length_encTraceSnap_zero r; nlinarith)
      (fun h => by have := hsafeSnaps_elem qc _ h; nlinarith)
  have hstInit : TMCompO
      (fun qc : CoreIn =>
        (⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩ : StepCheckState r))
      encCoreIn (encStepCheckState r) (coreT Dsn) (coreT Dsn) :=
    (encStepCheckState_mk_inO r (core_of_linear hw0 hDsn2) (core_of_linear hsb0 hDsn2)
      (core_const true hDsn2) (core_const false hDsn2) (core_const 0 hDsn2)
      (core_const (zeroSnap r) hDsn2)).weaken_same 128 fun qc => by
        have := core_in_le hDsn2 qc
        omega
  obtain ⟨dct, hhaltW⟩ := core_foldl_finish (cN := 1)
    (K := 4 * coreKsnap p.length r + 4 * r + 64) hDsn2
    hstInit hsafeSnapsW (fun q => stepCheckStep p q.1 q.2)
    (fun st => if st.started && st.ok then haltOutputRegAt st.prev 0 p else none)
    (stepCheckStep_polyTime p) (by
      open MultiTapeTM.ComputableInPolyTime in
      exact (bool_and' (encStepCheckState_started_polyTime r id')
        (encStepCheckState_ok_polyTime r id')).ite'
        ((haltOutputRegAt_polyTime 0 p).comp (encStepCheckState_prev_polyTime r id')) (const none))
    (fun qc => by have := hsafeSnaps_len qc; dsimp only [coreN]; omega)
    (fun qc j _ => by
      obtain ⟨hw, hsb, hi, hp⟩ := hst_inv qc j
      have hlen := length_encStepCheckState_le
        (streamState ⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩
          (fun q => stepCheckStep p q.1 q.2) (coreSafeSnaps p qc) j)
      rw [hw, hsb] at hlen
      have := core_wLen_le_W qc
      have := coreW_pos qc
      have := core_natLen_le_W (k := qc.1.stepBound) (qc := qc) (by dsimp only [coreN]; omega)
      have := core_natLen_le_W (qc := qc) (hi.trans (by dsimp only [coreN]; omega))
      have := hprev_len qc _ hp
      nlinarith)
    (fun qc s hs => (hsafeSnaps_elem qc s hs).trans (Nat.mul_le_mul_right _ (by omega)))
  have hv_len : ∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
      (coreKsnap p.length r + 1) * coreW qc := fun qc => by
    cases h : coreHaltFn p qc with
    | none => simp
    | some v =>
      obtain ⟨hne, _, _, _, _, hhalt⟩ :=
        (checkTraceAndHalt_eq_some_iff p qc.1.w qc.1.stepBound (coreSafeSnaps p qc) v).mp h
      have hl := length_haltOutputRegAt_le p ((coreSafeSnaps p qc).getLast hne)
      rw [hhalt, encOption_some, List.length_cons] at hl
      have := hsafeSnaps_elem qc _ (List.getLast_mem hne)
      have := coreW_pos qc
      simp only [Option.getD_some]
      nlinarith
  exact ⟨max Dsn dct, hDsn2.trans (le_max_left _ _),
    core_lift (le_max_left Dsn dct) hpfW,
    core_lift (le_max_left Dsn dct) hsafeSnapsW, hhaltW.of_enc_eq fun _ => rfl,
    hsafeSnaps_len, hsafeSnaps_elem, hv_len⟩

end Cslib.WordRAM
