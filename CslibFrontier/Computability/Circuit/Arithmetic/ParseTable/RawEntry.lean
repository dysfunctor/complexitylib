/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryCheck
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryWordRAM
public import CslibFrontier.Computability.WordRAM.ExactMemoryWindow.BoolCall
import CslibFrontier.Computability.WordRAM.Multiword.Exact.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Raw binary checks and initialization of a torus-entry query

The processor checks each guessed prime coordinate and rejects the zero vector.
It obtains each Fourier exponent from the two shifted row coordinates and the
monomial coordinate. Advice stores the coordinates of one and the two basis
tables. A boxed query is assembled in axis order, each point followed by its
powering digits, with the selected source-basis row at the end.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open CartierRow Turing.MultiTapeTM Cslib.Encoding ComputableInPolyTime

/-- One shifted box query and the guessed prime residues of its torus coordinate. -/
abbrev RawTorusAxis := EntryCoordinateQuery × List ℕ

/-- The encoding keeps the row words binary and charges every guess in the vector. -/
abbrev encRawTorusAxis : RawTorusAxis ↪ List Bool :=
  encProd encEntryCoordinateQuery (encList encNat)

/-- The raw coordinates and comparison guess, together with the common evaluator advice. -/
structure RawTorusEntry where
  /-- Prime modulus. -/
  modulus : ℕ
  /-- Number of digit wires for each power, charged in unary. -/
  digits : ℕ
  /-- The torus coordinates in axis order. -/
  axes : List RawTorusAxis
  /-- Prime coordinates of one in the auxiliary basis. -/
  one : List ℕ
  /-- Rows giving the auxiliary coordinates of the base-field basis. -/
  sourceRows : List (List ℕ)
  /-- Rows giving each projection functional on the auxiliary basis. -/
  targetRows : List (List ℕ)
  /-- Row number of the input basis element. -/
  source : ℕ
  /-- Row number of the output coordinate. -/
  target : ℕ
  /-- Shared straight-line prime-field code. -/
  code : List (ArithOp ℕ × List ℕ) × List ℕ
  /-- The natural represented by the comparison bits. -/
  guess : ℕ

/-- Binary words and framed rows for the complete raw input. -/
enc_structure encRawTorusEntry : RawTorusEntry where
  modulus : encNat,
  digits : encUnary,
  axes : (encList encRawTorusAxis),
  one : (encList encNat),
  sourceRows : (encList (encList encNat)),
  targetRows : (encList (encList encNat)),
  source : encNat,
  target : encNat,
  code : (Circuit.encCode (ArithOp.encoding encNat)),
  guess : encNat

/-- The per-axis check enforces the torus residue format, support box, and allotted power digits. -/
@[expose] def rawTorusAxisValid (p b w : ℕ) (a : RawTorusAxis) : Bool :=
  let (row, point) := a
  (decide (point.length = b) && point.all (fun x => decide (x < p))) &&
    (point.any (fun x => decide (0 < x)) &&
      (row.checkedPower.isSome && decide ((row.checkedPower.getD 0).size ≤ w)))

/-- Each axis starts with the point, followed by one vector per low-endian exponent bit. -/
@[expose] def rawTorusAxisInputs (w : ℕ) (one : List ℕ) (a : RawTorusAxis) : List ℕ :=
  let (row, point) := a
  point ++ ((List.range w).map fun j =>
    if (row.checkedPower.getD 0).testBit j then one else List.replicate one.length 0).flatten

/-- All inputs in the wire order of the compiled field circuit. -/
@[expose] def RawTorusEntry.inputs (a : RawTorusEntry) : List ℕ :=
  (a.axes.map (rawTorusAxisInputs a.digits a.one)).flatten ++ a.sourceRows.getD a.source []

/-- The target basis row supplies the output functional. -/
@[expose] def RawTorusEntry.weights (a : RawTorusEntry) : List ℕ :=
  a.targetRows.getD a.target []

/-- Reject invalid torus, box, basis-index and comparison guesses before evaluating a summand. -/
@[expose] def RawTorusEntry.accepts (a : RawTorusEntry) : Bool :=
  (decide (a.guess < a.modulus) && decide (a.source < a.sourceRows.length) &&
    decide (a.target < a.targetRows.length)) &&
  (a.axes.all (rawTorusAxisValid a.modulus a.one.length a.digits) &&
    acceptsProjectedModularEval (((a.modulus, a.inputs, a.code), a.weights), a.guess))

private theorem checkedPower_polyTime :
    ComputableInPolyTime (fun a : RawTorusAxis => a.1.checkedPower) encRawTorusAxis
      (Turing.MultiTapeTM.encOption encNat) :=
  computableInPolyTime_entryCoordinateCheckedPower.comp (fst _ _)

private theorem rawTorusAxisValid_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × RawTorusAxis => rawTorusAxisValid q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd encNat (encProd encUnary encUnary)) encRawTorusAxis) encBool := by
  let enc := encProd (encProd encNat (encProd encUnary encUnary)) encRawTorusAxis
  have hp : ComputableInPolyTime (fun q => q.1.1) enc encNat := (fst _ _).fst'
  have hb : ComputableInPolyTime (fun q => q.1.2.1) enc encUnary := (fst _ _).snd'.fst'
  have hw : ComputableInPolyTime (fun q => q.1.2.2) enc encUnary := (fst _ _).snd'.snd'
  have hpoint : ComputableInPolyTime (fun q => q.2.2) enc (encList encNat) := (snd _ _).snd'
  have hpower := checkedPower_polyTime.comp (snd (encProd encNat (encProd encUnary encUnary)) _)
  have hres : ComputableInPolyTime (fun q => q.2.2.all fun x => decide (x < q.1.1))
      enc encBool :=
    allWith (test := fun r : ℕ × ℕ => decide (r.2 < r.1))
      (binary_lt' (snd _ _) (fst _ _)) hp hpoint
  have hnonzero : ComputableInPolyTime (fun q => q.2.2.any fun x => decide (0 < x))
      enc encBool :=
    anyWithInput hpoint (binary_lt' (const 0) (snd _ _))
  apply bool_and' (bool_and' (unary_decide_eq
    ((ComputableInPolyTime.length encNat).comp hpoint) hb) hres)
  exact bool_and' hnonzero
    (bool_and' (optionIsSome hpower) (unary_le' (binary_size.comp (optionGetDWithInput hpower
      (const 0))) hw))

private theorem rawTorusAxisInputs_polyTime :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × RawTorusAxis =>
      rawTorusAxisInputs q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encNat)) encRawTorusAxis) (encList encNat) := by
  let enc := encProd (encProd encUnary (encList encNat)) encRawTorusAxis
  have hw : ComputableInPolyTime (fun q => q.1.1) enc encUnary := (fst _ _).fst'
  have hone : ComputableInPolyTime (fun q => q.1.2) enc (encList encNat) := (fst _ _).snd'
  have hpoint : ComputableInPolyTime (fun q => q.2.2) enc (encList encNat) := (snd _ _).snd'
  have hpower := checkedPower_polyTime.comp (snd (encProd encUnary (encList encNat)) _)
  have hdigit : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × RawTorusAxis) × ℕ =>
      if (q.1.2.1.checkedPower.getD 0).testBit q.2 then q.1.1.2
      else List.replicate q.1.1.2.length 0)
      (encProd enc encUnary) (encList encNat) := by
    have ht := binary_testBit
      ((optionGetDWithInput hpower (const 0)).comp (fst enc encUnary)) (snd enc encUnary)
    exact ite ht (hone.comp (fst _ _))
      (replicate (((ComputableInPolyTime.length encNat).comp hone).comp (fst _ _)) (const 0))
  exact listAppend' hpoint ((flatten encNat).comp (mapWithInput (range.comp hw) hdigit))

/-- Raw box checks, basis lookups, powering-digit initialization and modular comparison are
one polynomial-time Boolean computation. -/
theorem computableInPolyTime_RawTorusEntry_accepts :
    ComputableInPolyTime RawTorusEntry.accepts encRawTorusEntry encBool := by
  have h := id' (encIn := encRawTorusEntry)
  have hp := encRawTorusEntry_modulus_polyTime h
  have hw := encRawTorusEntry_digits_polyTime h
  have ha := encRawTorusEntry_axes_polyTime h
  have hone := encRawTorusEntry_one_polyTime h
  have hsr := encRawTorusEntry_sourceRows_polyTime h
  have htr := encRawTorusEntry_targetRows_polyTime h
  have hsi := encRawTorusEntry_source_polyTime h
  have hti := encRawTorusEntry_target_polyTime h
  have hc := encRawTorusEntry_code_polyTime h
  have hg := encRawTorusEntry_guess_polyTime h
  have hb := (ComputableInPolyTime.length encNat).comp hone
  have haxes := allWith rawTorusAxisValid_polyTime (hp.prod (hb.prod hw)) ha
  have haxis : ComputableInPolyTime
      (fun a : RawTorusEntry × RawTorusAxis => rawTorusAxisInputs a.1.digits a.1.one a.2)
      (encProd encRawTorusEntry encRawTorusAxis) (encList encNat) :=
    rawTorusAxisInputs_polyTime.comp (((hw.prod hone).comp (fst _ _)).prod (snd _ _))
  have haxisInputs := mapWithInput (encA := encRawTorusAxis) (encB := encList encNat)
    (f := fun (a : RawTorusEntry) axis => rawTorusAxisInputs a.digits a.one axis) ha haxis
  have hinit : ComputableInPolyTime RawTorusEntry.inputs encRawTorusEntry (encList encNat) :=
    listAppend' ((flatten encNat).comp haxisInputs) (listGetD_binary [] hsr hsi)
  have hweights : ComputableInPolyTime RawTorusEntry.weights encRawTorusEntry (encList encNat) :=
    listGetD_binary [] htr hti
  have hsCount := unary_to_binary.comp ((ComputableInPolyTime.length (encList encNat)).comp hsr)
  have htCount := unary_to_binary.comp ((ComputableInPolyTime.length (encList encNat)).comp htr)
  have hs := binary_lt' hsi hsCount
  have ht := binary_lt' hti htCount
  exact bool_and' (bool_and' (bool_and' (binary_lt' hg hp) hs) ht)
    (bool_and' haxes (computableInPolyTime_acceptsProjectedModularEval.comp
      (((hp.prod (hinit.prod hc)).prod hweights).prod hg)))


/-- One exact WordRAM checks and evaluates the raw query, including invalid branches.
The work addresses and executed ticks are polynomial in the whole encoded input length. -/
theorem exists_rawTorusEntry_wordRAM :
    ∃ (r : ℕ) (proc : Cslib.WordRAM.Program .exact r) (T D : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded D ∧
      ∀ (a : RawTorusEntry) (w : ℕ), D (encRawTorusEntry a).length < 2 ^ w →
        ∃ ticks ≤ T (encRawTorusEntry a).length,
          Cslib.WordRAM.Executes w proc (.init ((encRawTorusEntry a).map Bool.toNat))
            a.accepts.toNat ticks :=
  computableInPolyTime_RawTorusEntry_accepts.exists_exactWordRAM_bool

/-- The same raw checker runs as a local register block in a polynomial scratch window.
The surrounding program's memory is preserved at every address outside that window. -/
theorem exists_rawTorusEntry_scratch :
    ∃ (r : ℕ) (c : Cslib.WordRAM.Code .exact (r + 2)) (out : Fin (r + 2)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧
      ∀ (a : RawTorusEntry) W b (x : Cslib.WordRAM.Data (r + 2)),
        let n := (encRawTorusEntry a).length
        let input := (encRawTorusEntry a).map Bool.toNat
        Cslib.WordRAM.Fits W (b + L n) →
        x.regs Cslib.WordRAM.ExactMemoryWindow.base = b →
        (∀ i : Fin r, x.regs (i.castAdd 2) = 0) →
        (∀ j < L n, x.mem (b + j) = (Cslib.WordRAM.Data.init input : Cslib.WordRAM.Data r).mem j) →
        ∃ y, Cslib.WordRAM.ExecWithin W c x y (T n) ∧ y.regs out = a.accepts.toNat ∧
          ∀ j, j < b ∨ b + L n ≤ j → y.mem j = x.mem j :=
  by
    obtain ⟨r, c, out, T, L, hT, hL, run⟩ :=
      computableInPolyTime_RawTorusEntry_accepts.exists_exactWordRAM_bool_window
    exact ⟨r, c, out, T, L, hT, hL, fun a W b x hfit => run a W b x hfit.le⟩

/-- A uniform upper bound on the raw input length gives one fixed scratch reservation
and clock for every query satisfying that bound. -/
theorem exists_rawTorusEntry_scratch_of_length_le :
    ∃ (r : ℕ) (c : Cslib.WordRAM.Code .exact (r + 2)) (out : Fin (r + 2)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧
      ∀ (a : RawTorusEntry) (U W b : ℕ) (x : Cslib.WordRAM.Data (r + 2)),
        let input := (encRawTorusEntry a).map Bool.toNat
        (encRawTorusEntry a).length ≤ U →
        Cslib.WordRAM.Fits W (b + L U) →
        x.regs Cslib.WordRAM.ExactMemoryWindow.base = b →
        (∀ i : Fin r, x.regs (i.castAdd 2) = 0) →
        (∀ j < L U, x.mem (b + j) = (Cslib.WordRAM.Data.init input : Cslib.WordRAM.Data r).mem j) →
        ∃ y, Cslib.WordRAM.ExecWithin W c x y (T U) ∧ y.regs out = a.accepts.toNat ∧
          ∀ j, j < b ∨ b + L U ≤ j → y.mem j = x.mem j := by
  obtain ⟨r, code, out, T, L, hT, hL, he⟩ := exists_rawTorusEntry_scratch
  obtain ⟨c, d, hbound⟩ := exists_timeSpace_bound hT hL
  let limit := fun n : ℕ => c * (n + 1) ^ d
  have hlimit : PolynomiallyBounded limit := .of_forall_le c d fun _ => le_rfl
  refine ⟨r, code, out, limit, limit, hlimit, hlimit, ?_⟩
  intro a U W b x input hU hfit hbase hzero hmem
  obtain ⟨ht, hl⟩ := hbound hU
  obtain ⟨y, hy, hout, hframe⟩ := he a W b x (hfit.of_le (Nat.add_le_add_left hl b))
    hbase hzero (fun j hj => hmem j (hj.trans_le hl))
  exact ⟨y, hy.mono ht, hout, fun j hj =>
    hframe j (hj.imp_right ((Nat.add_le_add_left hl b).trans ·))⟩

/-- The public caller may reuse the register bank. Resetting it is part of the
native instruction budget, and the entire calculation stays inside the reserved window. -/
theorem exists_rawTorusEntry_scratch_call :
    ∃ (r : ℕ) (code : Cslib.WordRAM.Code .exact (r + 2)) (out : Fin (r + 2)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧
      ∀ (a : RawTorusEntry) (U W b : ℕ) (x : Cslib.WordRAM.Data (r + 2)),
        let input := (encRawTorusEntry a).map Bool.toNat
        (encRawTorusEntry a).length ≤ U →
        Cslib.WordRAM.Fits W (b + L U) →
        x.regs Cslib.WordRAM.ExactMemoryWindow.base = b →
        (∀ j < L U, x.mem (b + j) = (Cslib.WordRAM.Data.init input : Cslib.WordRAM.Data r).mem j) →
        ∃ y, Cslib.WordRAM.ExecWithin W code x y (T U) ∧ y.regs out = a.accepts.toNat ∧
          ∀ j, j < b ∨ b + L U ≤ j → y.mem j = x.mem j := by
  obtain ⟨r, code, out, T, L, hT, hL, he⟩ := exists_rawTorusEntry_scratch_of_length_le
  let bank := List.ofFn (Fin.castAdd 2 : Fin r → Fin (r + 2))
  refine ⟨r, .seq (Cslib.WordRAM.Multiword.Exact.clearCode bank) code, out,
    fun U => bank.length + T U, L, (PolynomiallyBounded.const bank.length).add hT, hL, ?_⟩
  intro a U W b x input hU hfit hbase hmem
  obtain ⟨y, hy, zero, hm, keep⟩ :=
    Cslib.WordRAM.Multiword.Exact.exec_clearCode (w := W) bank x
  have hb : y.regs Cslib.WordRAM.ExactMemoryWindow.base =
      x.regs Cslib.WordRAM.ExactMemoryWindow.base := by
    apply keep
    intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact i.isLt.ne (congrArg Fin.val hi)
  have hr (i : Fin r) : y.regs (i.castAdd 2) = 0 :=
    zero _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  obtain ⟨z, hz, hout, hframe⟩ := he a U W b y hU hfit (hb.trans hbase) hr
    (fun j hj => (congrFun hm (b + j)).trans (hmem j hj))
  exact ⟨z, hy.seq hz, hout, fun j hj => (hframe j hj).trans (congrFun hm j)⟩

/-- A per-axis word passes exactly when it is a canonical nonzero residue vector
and the support check returns an exponent fitting the powering wires. -/
theorem rawTorusAxisValid_iff (p b w : ℕ) (row : EntryCoordinateQuery) (point : List ℕ) :
    rawTorusAxisValid p b w (row, point) = true ↔
      point.length = b ∧ (∀ x ∈ point, x < p) ∧ (∃ x ∈ point, 0 < x) ∧
        ∃ e, row.checkedPower = some e ∧ e < 2 ^ w := by
  simp only [rawTorusAxisValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true]
  cases row.checkedPower <;> simp [Nat.size_le, and_assoc]

end Cslib.Circuits.Arithmetic.ParseTable

end
