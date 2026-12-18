/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Time
public import CslibFrontier.DataStructure.WordRAM.Randomized.ObliviousSequence
public import Mathlib.Data.Nat.BitIndices
import CslibFrontier.Computability.WordRAM.FourRussians.AlgoCorollaries
import CslibFrontier.DataStructure.WordRAM.FourRussians.ObliviousFixed
import CslibFrontier.Foundations.Data.Nat.Bitwise.SumTree
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Certified Fixed-Capacity Oblivious Popcount Filter

Instantiates `elimFriendly_fullWord_obliviousSequence` on an oblivious randomized XOR-masked
popcount filter (`popcountFilterSpec w`) over `popcountFamily`, compiling it to plain
`Basis.standard` with lookup tables confined within `extra w` overhead and bounded space
and preprocessing time.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.PopcountFilterOp`: query operations of the
  XOR-masked popcount filter.
* `Cslib.DataStructure.WordRAM.FourRussians.popcountFilterSpec`: oblivious specification sampling
  a uniform `(w - 1)`-bit mask `m` and returning `(x ^^^ m.val).bitIndices.length` on each query.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.popcountFilterSpec_complementary_sum`: for `(w - 1)`-bit
  complementary queries `x` and `x ^^^ (2 ^ (w - 1) - 1)`, any supported transcript of
  `popcountFilterSpec w` has exact masked popcount outputs summing to `w - 1`.
* `Cslib.DataStructure.WordRAM.FourRussians.randPopcountFilterFixed`: certified plain
  `Basis.standard` implementation under `wMin ≤ w` and `Fits w (base + 1 + extra w)`,
  with `O((max M 1) ^ δ)` space and build-time bounds whenever `w ≤ logWidth Cw M` (`Cw = 0` gives
  `logWidth 0 M = 0`).

## Implementation notes

Promotes `unifFin_pow_sub_one_map` and `filter_xor_fit` for reuse by sibling oblivious XOR-masked
popcount constructions.
-/

open Cslib.WordRAM.FourRussians

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.DataStructure Cslib.Probability
open Cslib.DataStructure.SeedCoupled (LatentState StepOutcome SeqOutcome)
open scoped ENNReal

/-- Convert a mapped `ProbComp.unifFin (2 ^ (w - 1) - 1)` sampling distribution into a mapped
uniform distribution over `Fin (2 ^ (w - 1))`. -/
theorem unifFin_pow_sub_one_map {α : Type*} (w : ℕ) (f : ℕ → α) :
    ((ProbComp.unifFin (2 ^ (w - 1) - 1)).eval.map fun k => f k.val) =
      (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => f m.val := by
  rw [ProbComp.eval_unifFin, ← PMF.uniformOfFintype_map_equiv
    (finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)), PMF.map_comp]
  rfl

private theorem execCodeDistAvoid_cap_alu_inl {F : MixedOpFamily} {Lc Lf r lo hi w : ℕ}
    (f : StandardOp) (dst : Fin r) (args : Fin (Basis.standard.Arity f) → Fin r)
    {x y : Data r} (he : (Op.alu (B := .standard) f dst args).eval w x = some y) :
    ExecCodeDistAvoid lo hi w
      (.op (capMixedOp (F := F) (B := .standard) Lc Lf (.alu (.inl f) dst args)))
      x (PMF.pure y) 1 :=
  ExecCodeDistAvoid.op trivial he

private theorem execCodeDistAvoid_cap_width {F : MixedOpFamily} {Lc Lf r lo hi w : ℕ}
    (dst : Fin r) {x : Data r} :
    ExecCodeDistAvoid lo hi w
      (.op (capMixedOp (F := F) (B := .standard) Lc Lf (.alu (.inl .width) dst Fin.elim0)))
      x (PMF.pure (x.set dst w)) 1 :=
  execCodeDistAvoid_cap_alu_inl .width dst Fin.elim0 (by
    simp only [Op.eval, StandardOp.eval, Data.put, Fits, Option.bind_eq_bind, Option.bind_some,
      Nat.lt_two_pow_self, ↓reduceIte])

private theorem execCodeDistAvoid_cap_bin {F : MixedOpFamily} {Lc Lf r lo hi w val : ℕ}
    (f : BinOp) (dst a0 a1 : Fin r) {x : Data r}
    (hv : f.eval (x.regs a0) (x.regs a1) = val) (hf : Fits w val) :
    ExecCodeDistAvoid lo hi w
      (.op (capMixedOp (F := F) (B := .standard) Lc Lf (.alu (.inl (.bin f)) dst ![a0, a1])))
      x (PMF.pure (x.set dst val)) 1 :=
  execCodeDistAvoid_cap_alu_inl (.bin f) dst ![a0, a1] (by
    change Data.put w x dst (f.eval (x.regs a0) (x.regs a1)) = some (x.set dst val)
    rw [hv, Data.put_of_fits hf])

/-- Operations of the oblivious randomized XOR-masked popcount filter. -/
inductive PopcountFilterOp : Type
  | query (x : ℕ)
  deriving DecidableEq

/-- Specification of the oblivious XOR-masked popcount filter using a uniform `(w - 1)`-bit
random mask `m ~ Uniform(Fin (2 ^ (w - 1)))`. -/
@[expose] noncomputable def popcountFilterSpec (w : ℕ) : ObliviousSequenceSpec.{0, 0} where
  Op := PopcountFilterOp
  Result _ := ℕ
  ValidOpSeq ops := ∀ o ∈ ops, match o with | .query x => x < 2 ^ w
  Contract ops ν := ν = (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m =>
    ops.map fun | .query x => ⟨.query x, (x ^^^ m.val).bitIndices.length⟩

/-- For any two `(w - 1)`-bit complementary queries `x` and `x ^^^ (2 ^ (w - 1) - 1)`, any
supported transcript of `popcountFilterSpec w` has exact masked popcount outputs summing to
`w - 1`. -/
theorem popcountFilterSpec_complementary_sum {w x : ℕ} (hx : x < 2 ^ (w - 1))
    {ν : PMF (List (Sigma (popcountFilterSpec w).Result))}
    (hcon : (popcountFilterSpec w).Contract [.query x, .query (x ^^^ (2 ^ (w - 1) - 1))] ν)
    {tr : List (Sigma (popcountFilterSpec w).Result)} (htr : tr ∈ ν.support) :
    ∃ r₁ r₂ : ℕ, tr = [⟨.query x, r₁⟩, ⟨.query (x ^^^ (2 ^ (w - 1) - 1)), r₂⟩] ∧
      r₁ + r₂ = w - 1 := by
  dsimp only [popcountFilterSpec] at hcon
  subst hcon
  rcases (PMF.mem_support_map_iff _ _ _).mp htr with ⟨m, _, rfl⟩
  refine ⟨(x ^^^ m.val).bitIndices.length, ((x ^^^ (2 ^ (w - 1) - 1)) ^^^ m.val).bitIndices.length,
    rfl, ?_⟩
  have hxm : x ^^^ m.val < 2 ^ (w - 1) := Nat.xor_lt_two_pow hx m.isLt
  have hcm : (x ^^^ (2 ^ (w - 1) - 1)) ^^^ m.val < 2 ^ (w - 1) :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx (by omega)) m.isLt
  rw [← Nat.sum_testBit_eq_length_bitIndices hxm, ← Nat.sum_testBit_eq_length_bitIndices hcm,
    ← Finset.sum_add_distrib]
  have hsum : (∑ j ∈ Finset.range (w - 1),
      (((x ^^^ m.val).testBit j).toNat +
        (((x ^^^ (2 ^ (w - 1) - 1)) ^^^ m.val).testBit j).toNat)) =
      ∑ _ ∈ Finset.range (w - 1), 1 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have htb : (2 ^ (w - 1) - 1).testBit j = true := by
      rw [Nat.testBit_two_pow_sub_one (w - 1) j, decide_eq_true (Finset.mem_range.mp hj)]
    simp only [Nat.testBit_xor, htb]
    cases x.testBit j <;> cases m.val.testBit j <;> rfl
  simpa only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, mul_one] using hsum

private def popcountFilterProg :
    Cslib.WordRAM.SubroutineCode (popcountFamily.toBasis .standard none none) 6 0 where
  allocSpan := .seq (.op (.copy 4 5))
    (.seq (.op (.const 0 1))
      (.seq (.op (.alu (.inl (.bin .add)) 5 ![5, 0])) (.op (.const 0 0))))
  initSetup := .seq (.op (.alu (.inl .width) 0 Fin.elim0))
    (.seq (.op (.const 2 1))
      (.seq (.op (.alu (.inl (.bin .sub)) 0 ![0, 2]))
        (.seq (.op (.alu (.inl (.bin .shiftLeft)) 2 ![2, 0]))
          (.seq (.op (.const 0 1))
            (.seq (.op (.alu (.inl (.bin .sub)) 2 ![2, 0]))
              (.seq (.rand 0 2)
                (.seq (.op (.store 4 0))
                  (.seq (.op (.const 0 0)) (.op (.const 2 0))))))))))
  code := .seq (.op (.load 2 4))
    (.seq (.op (.alu (.inl (.bin .xor)) 0 ![0, 2]))
      (.seq (.op (.alu (.inl .width) 2 Fin.elim0))
        (.seq (.op (.alu (.inr ⟨0, Nat.zero_lt_one⟩) 0 ![2, 0]))
          (.op (.const 2 0)))))
  frontierReg := 5
  baseReg := 4
  initParams := Fin.elim0
  curReg := 1
  zeroReg := 2
  oneReg := 3
  incCur := Op.alu (.inl (.bin .add)) 1 ![1, 3]
  input i := i = 0
  output := 0

private def filterEncode : PopcountFilterOp → Fin 6 → ℕ
  | .query x => ![x, 0, 0, 0, 0, 0]

private def filterDecode {w : ℕ} :
    (o : PopcountFilterOp) → (Fin 6 → ℕ) → Option ((popcountFilterSpec w).Result o)
  | .query _, regs => some (regs 0)

/-- A `(w - 1)`-bit mask XORed with a `w`-bit value stays in `2 ^ w`, and its popcount fits in
`w` bits whenever `1 ≤ w`. -/
theorem filter_xor_fit {w x : ℕ} (hw : 1 ≤ w) (hx : x < 2 ^ w) (m : Fin (2 ^ (w - 1))) :
    x ^^^ m.val < 2 ^ w ∧ Fits w (x ^^^ m.val).bitIndices.length :=
  have hxm : x ^^^ m.val < 2 ^ w :=
    Nat.xor_lt_two_pow hx (m.isLt.trans (Nat.pow_lt_pow_right (by omega) (by omega)))
  ⟨hxm, (popcountBitOp_le w ⟨x ^^^ m.val, hxm⟩).trans_lt Nat.lt_two_pow_self⟩

private theorem filter_init_post {lo hi w base : ℕ} (hdis : hi ≤ base) (d0 : Data 6)
    (hb : d0.regs 4 = base) (y : Data 6)
    (hy : y ∈ ((PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => d0.set 0 m.val).support) :
    ExecCodeDistAvoid (B := popcountFamily.toBasis .standard (some 0) (some w)) lo hi w
      (.seq (.op (.store 4 0)) (.seq (.op (.const 0 0)) (.op (.const 2 0))))
      y (PMF.pure (((y.write base (y.regs 0)).set 0 0).set 2 0)) 3 := by
  rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨m, _, rfl⟩
  have hr4 : (d0.set 0 m.val).regs 4 = base := hb
  refine ExecCodeDistBy.mono (T := (1 : ℝ≥0∞) + (1 + 1)) ?_ (by norm_num)
  exact ExecCodeDistBy.seq_pure
    (ExecCodeDistAvoid.op (o := .store 4 0)
      (y := (d0.set 0 m.val).write base ((d0.set 0 m.val).regs 0)) (Or.inr (hr4 ▸ hdis))
      (by simp only [Op.eval, Fin.isValue, hr4, Data.set_regs, Function.update_self]))
    (ExecCodeDistBy.seq_pure (ExecCodeDistAvoid.const 0 0 (fits_zero w))
      (ExecCodeDistAvoid.const 2 0 (fits_zero w)))

private theorem filter_initSetup_exec {lo hi w base : ℕ} (hw : 1 ≤ w)
    (hdis : hi ≤ base) {x₁ : Data 6} (hx₁ : x₁.Bounded w) (hb : x₁.regs 4 = base) :
    let d_m := fun m : Fin (2 ^ (w - 1)) =>
      (((x₁.write base m.val).set 0 0).set 2 0 : Data 6)
    ExecCodeDistAvoid lo hi w (capMixedCode 0 w popcountFilterProg.initSetup) x₁
      ((PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map d_m) 10 ∧
      ∀ m : Fin (2 ^ (w - 1)), (d_m m).Bounded w ∧ (d_m m).regs 4 = base ∧
        (d_m m).regs 5 = x₁.regs 5 ∧ (d_m m).mem base = m.val ∧
        Modifies (Block.mk base 1).footprint x₁.mem (d_m m).mem := by
  intro d_m
  have hlt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
  have hsub : Fits w (2 ^ (w - 1) - 1) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt
  let d0 : Data 6 :=
    (((((x₁.set 0 w).set 2 1).set 0 (w - 1)).set 2 (2 ^ (w - 1))).set 0 1).set 2 (2 ^ (w - 1) - 1)
  have hd0_eq : d0 = (x₁.set 0 1 |>.set 2 (2 ^ (w - 1) - 1)) :=
    Data.ext (funext fun i => by fin_cases i <;> rfl) rfl
  have hr2 : d0.regs 2 = 2 ^ (w - 1) - 1 := by
    simp only [hd0_eq, Data.set, Fin.isValue, Function.update_self]
  have hrand : ExecCodeDistAvoid (B := popcountFamily.toBasis .standard (some 0) (some w))
      lo hi w (.rand 0 2) d0
      ((PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => d0.set 0 m.val) 1 := by
    rw [← unifFin_pow_sub_one_map, ← hr2]
    exact ExecCodeDistAvoid.rand (hr2.symm ▸ hsub)
  let tailStep (y : Data 6) : Data 6 := ((y.write base (y.regs 0)).set 0 0).set 2 0
  have hrand_post := (hrand.seq (filter_init_post hdis d0 hb)).mono
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have hsetup : ExecCodeDistAvoid lo hi w (capMixedCode 0 w popcountFilterProg.initSetup) x₁
      (((PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => d0.set 0 m.val).bind
        fun y => PMF.pure (tailStep y)) (1 + (1 + (1 + (1 + (1 + (1 + (1 + 3))))))) := by
    dsimp only [popcountFilterProg, capMixedCode, Cslib.Program.Code.map, Sum.elim,
      Function.comp_def, Sum.map, id]
    exact ExecCodeDistBy.seq_pure (execCodeDistAvoid_cap_width 0)
      (ExecCodeDistBy.seq_pure (ExecCodeDistAvoid.const 2 1 (Nat.one_lt_two_pow (by omega)))
      (ExecCodeDistBy.seq_pure (execCodeDistAvoid_cap_bin .sub 0 0 2
        rfl ((Nat.sub_le w 1).trans_lt Nat.lt_two_pow_self))
      (ExecCodeDistBy.seq_pure (execCodeDistAvoid_cap_bin .shiftLeft 2 2 0
        ((Nat.shiftLeft_eq 1 (w - 1)).trans (one_mul _)) hlt)
      (ExecCodeDistBy.seq_pure (ExecCodeDistAvoid.const 0 1 (Nat.one_lt_two_pow (by omega)))
      (ExecCodeDistBy.seq_pure (execCodeDistAvoid_cap_bin .sub 2 2 0 rfl hsub) hrand_post)))))
  have hdm : (((PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => d0.set 0 m.val).bind
      fun y => PMF.pure (tailStep y)) = (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map d_m := by
    rw [PMF.bind_map]
    refine congrArg _ (funext fun m => congrArg PMF.pure (Data.ext (funext fun i => ?_) rfl))
    dsimp only [d_m, tailStep]
    rw [hd0_eq]
    fin_cases i <;> rfl
  refine ⟨(hdm ▸ hsetup).mono (by norm_num), fun m => ⟨((hx₁.write (m.isLt.trans hlt)).set
      (fits_zero w)).set (fits_zero w),
    hb, rfl, (by simp only [d_m, Data.set, Data.write, Function.update_self]),
    fun a ha => by
      simp only [d_m, Data.write, Data.set, Block.mem_footprint, Block.Owns] at ha ⊢
      update_simp⟩⟩

private theorem filter_step_exec {lo hi w base : ℕ} (hw : 1 ≤ w)
    {x : ℕ} (hx_lt : x < 2 ^ w) (m : Fin (2 ^ (w - 1))) {d : Data 6}
    (hd4 : d.regs 4 = base) (hd_base : d.mem base = m.val) :
    let prep := (capSubroutine 0 w popcountFilterProg).prepare filterEncode
      (PopcountFilterOp.query x) d
    ExecCodeDistAvoid lo hi w (capMixedCode 0 w popcountFilterProg.code) prep
      (PMF.pure ((prep.set 0 (x ^^^ m.val).bitIndices.length).set 2 0)) 5 := by
  intro prep
  obtain ⟨hxm_lt, hpop_fit⟩ := filter_xor_fit hw hx_lt m
  have hp4 : prep.regs 4 = base := hd4
  dsimp only [popcountFilterProg, capMixedCode, Cslib.Program.Code.map, Sum.elim, Function.comp_def,
    Sum.map]
  have hfin : ((((prep.set 2 m.val).set 0 (x ^^^ m.val)).set 2 w).set 0
      (x ^^^ m.val).bitIndices.length).set 2 0 =
      (prep.set 0 (x ^^^ m.val).bitIndices.length).set 2 0 :=
    Data.ext (funext fun i => by fin_cases i <;> rfl) rfl
  refine ExecCodeDistBy.mono (T := (1 : ℝ≥0∞) + (1 + (1 + (1 + 1)))) ?_ (by norm_num)
  rw [← hfin]
  exact ExecCodeDistBy.seq_pure (ExecCodeDistAvoid.op trivial (by
      simp only [Op.eval, capMixedOp, Fin.isValue, hp4,
        show prep.mem base = m.val from hd_base]))
    (ExecCodeDistBy.seq_pure (execCodeDistAvoid_cap_bin (F := popcountFamily) (.xor) 0 0 2
      (x := prep.set 2 m.val) (val := x ^^^ m.val) rfl hxm_lt)
    (ExecCodeDistBy.seq_pure (execCodeDistAvoid_cap_width 2)
    (ExecCodeDistBy.seq_pure (ExecCodeDistAvoid.op trivial
      (popcountFamily_op_eval 0 2 0 (le_refl w) rfl rfl hxm_lt hpop_fit))
    (ExecCodeDistAvoid.const 2 0 (fits_zero w)))))

private def filterStepData (w x : ℕ) (d : Data 6) (m : Fin (2 ^ (w - 1))) : Data 6 :=
  let prep := (capSubroutine 0 w popcountFilterProg).prepare filterEncode
    (PopcountFilterOp.query x) d
  (prep.set 0 (x ^^^ m.val).bitIndices.length).set 2 0

private theorem filter_input_fit {w x : ℕ} (hx_lt : x < 2 ^ w) :
    ∀ i, (capSubroutine 0 w popcountFilterProg).input i = true →
      Fits w (filterEncode (.query x) i) := fun i hi => by
  have hi0 : i = 0 := by
    simpa only [Fin.isValue, capSubroutine, popcountFilterProg, decide_eq_true_eq] using hi
  exact hi0 ▸ hx_lt

private theorem filterStepData_bounded {w x : ℕ} (hw : 1 ≤ w) (hx_lt : x < 2 ^ w)
    {d : Data 6} (hd : d.Bounded w) (m : Fin (2 ^ (w - 1))) :
    (filterStepData w x d m).Bounded w :=
  let hbd_in := (capSubroutine 0 w popcountFilterProg).prepare_bounded filterEncode hd
    (filter_input_fit hx_lt)
  ((hbd_in.set (filter_xor_fit hw hx_lt m).2).set (fits_zero w))

private theorem filter_steps_avoid {lo hi w base : ℕ} (hw : 1 ≤ w) (ops : List PopcountFilterOp)
    (hval : (popcountFilterSpec w).ValidOpSeq ops)
    (d_m : Fin (2 ^ (w - 1)) → Data 6)
    (hm : ∀ m, (d_m m).Bounded w ∧ (d_m m).regs 4 = base ∧ (d_m m).mem base = m.val)
    (tr : Fin (2 ^ (w - 1)) → List (Sigma (popcountFilterSpec w).Result)) :
    ∃ ν_final : PMF (SeqOutcome (Fin (2 ^ (w - 1))) (popcountFilterSpec w).Result (Data 6)),
      ExecStepsAvoid (capSubroutine 0 w popcountFilterProg) (popcountFilterSpec w)
        (Fin (2 ^ (w - 1))) lo hi w base 1 filterEncode (filterDecode (w := w)) ops
        ((PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => ⟨m, d_m m, tr m⟩)
        ν_final (5 * ops.length : ℕ) ∧
      ν_final.map SeqOutcome.transcript =
        (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m =>
          tr m ++ ops.map fun | .query x => ⟨.query x, (x ^^^ m.val).bitIndices.length⟩ := by
  induction ops generalizing d_m tr with
  | nil =>
    refine ⟨(PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => ⟨m, d_m m, tr m⟩, ?_, ?_⟩
    · rw [List.length_nil, Nat.mul_zero, Nat.cast_zero]
      exact .nil _
    · simp only [PMF.map_comp, Function.comp_def, List.map_nil, List.append_nil]
  | cons o os ih =>
    rcases o with ⟨x⟩
    have hx_lt : x < 2 ^ w := hval (.query x) List.mem_cons_self
    let d_m' := fun m => filterStepData w x (d_m m) m
    let tr' := fun m => tr m ++ [⟨PopcountFilterOp.query x, (x ^^^ m.val).bitIndices.length⟩]
    have hm' : ∀ m, (d_m' m).Bounded w ∧ (d_m' m).regs 4 = base ∧ (d_m' m).mem base = m.val := by
      intro m
      obtain ⟨hmb, hm4, hmbv⟩ := hm m
      refine ⟨filterStepData_bounded hw hx_lt hmb m,
        by
          simp only [d_m', filterStepData, Data.set_regs]
          update_simp
          exact hm4,
        by simp only [d_m', filterStepData, Data.set_mem, SubroutineCode.prepare_mem, hmbv]⟩
    obtain ⟨ν_fin, hst_tail, htr_tail⟩ :=
      ih (fun o ho => hval o (List.mem_cons_of_mem _ ho)) d_m' hm' tr'
    let μ := PMF.uniformOfFintype (Fin (2 ^ (w - 1)))
    let μ_step (t : SeqOutcome (Fin (2 ^ (w - 1))) (popcountFilterSpec w).Result (Data 6)) :
        PMF (StepOutcome (Fin (2 ^ (w - 1)))
          ((popcountFilterSpec w).Result (PopcountFilterOp.query x)) (Data 6)) :=
      PMF.pure
        ⟨t.latent, filterStepData w x t.data t.latent, (x ^^^ t.latent.val).bitIndices.length⟩
    have hν₁ : (μ.map fun m => (⟨m, d_m m, tr m⟩ : SeqOutcome _ _ (Data 6))).bind
          (fun t => (μ_step t).map (t.appendStep (.query x))) =
        μ.map fun m => (⟨m, d_m' m, tr' m⟩ : SeqOutcome _ _ (Data 6)) := by
      rw [PMF.bind_map]
      simp only [Function.comp_def, μ_step, PMF.map, PMF.pure_bind, SeqOutcome.appendStep,
        d_m', tr']
    have hcost : (∑' t, (μ.map fun m => (⟨m, d_m m, tr m⟩ : SeqOutcome _ _ (Data 6))) t *
        (5 : ℝ≥0∞)) + ((5 * os.length : ℕ) : ℝ≥0∞) =
        ((5 * (PopcountFilterOp.query x :: os).length : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      norm_cast
      simp only [List.length_cons, Nat.mul_succ, Nat.add_comm]
    refine ⟨ν_fin, hcost ▸ Randomized.ExecStepsBy.cons (μ_step := μ_step) (T_step := fun _ => 5)
      (fun t ht => ?_) (hν₁ ▸ hst_tail), htr_tail.trans ?_⟩
    · rcases (PMF.mem_support_map_iff _ _ _).mp ht with ⟨m, _, rfl⟩
      obtain ⟨hmb, hm4, hmbv⟩ := hm m
      have hfin := filter_input_fit hx_lt
      refine ⟨hmb, hfin, (capSubroutine 0 w popcountFilterProg).prepare_bounded _ hmb hfin, ?_,
        fun q hq => ?_⟩
      · rw [show (μ_step ⟨m, d_m m, tr m⟩).map StepOutcome.data =
            PMF.pure (filterStepData w x (d_m m) m) from by
          simp only [PMF.map, Function.comp_def, PMF.pure_bind, μ_step]]
        exact filter_step_exec hw hx_lt m hm4 hmbv
      · simp only [μ_step, PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        exact ⟨filterStepData_bounded hw hx_lt hmb m, by
          dsimp only [filterDecode, popcountFilterSpec, filterStepData, Data.set]
          update_simp, fun _ _ => rfl⟩
    · simp only [tr', List.map_cons, List.append_assoc, List.singleton_append]

private theorem filterRaw_clear_nodup (w : ℕ) :
    [(capSubroutine 0 w popcountFilterProg).curReg,
      (capSubroutine 0 w popcountFilterProg).zeroReg,
      (capSubroutine 0 w popcountFilterProg).oneReg,
      (capSubroutine 0 w popcountFilterProg).baseReg,
      (capSubroutine 0 w popcountFilterProg).frontierReg].Nodup := by
  simp only [capSubroutine, popcountFilterProg]
  decide

private theorem filterRaw_incCur_eval (w : ℕ) {x : Data 6}
    (h1 : x.regs (capSubroutine 0 w popcountFilterProg).oneReg = 1)
    (hfit' : Fits w (x.regs (capSubroutine 0 w popcountFilterProg).curReg + 1)) :
    (capSubroutine 0 w popcountFilterProg).incCur.eval w x =
      some (x.set (capSubroutine 0 w popcountFilterProg).curReg
        (x.regs (capSubroutine 0 w popcountFilterProg).curReg + 1)) := by
  have h1' : _ := h1
  have hf' : _ < 2 ^ w := hfit'
  dsimp only [capSubroutine, popcountFilterProg] at h1' hf' ⊢
  exact show (Op.alu (B := .standard) (.bin .add) 1 ![1, 3]).eval w x = _ from by
    simp only [Op.eval, StandardOp.eval, BinOp.eval, StandardOp.arity, Fin.isValue,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1',
      Data.put, Fits, Option.bind_eq_bind, Option.bind_some, hf', ↓reduceIte]

private theorem filterRaw_span_exec (w base : ℕ) (hw : 1 ≤ w) (hfit : Fits w (base + 1))
    {x : Data 6} (hfr : x.regs (capSubroutine 0 w popcountFilterProg).frontierReg = base) :
    ∃ x₁, ExecWithin w (capSubroutine 0 w popcountFilterProg).allocSpan x x₁ 4 ∧
      x₁.mem = x.mem ∧ x₁.regs (capSubroutine 0 w popcountFilterProg).baseReg = base ∧
      x₁.regs (capSubroutine 0 w popcountFilterProg).frontierReg = base + 1 ∧
      ∀ j, x₁.regs ((capSubroutine 0 w popcountFilterProg).initParams j) = Fin.elim0 j := by
  have hfr5 : x.regs 5 = base := hfr
  have hfit' : base + 1 < 2 ^ w := hfit
  dsimp only [capSubroutine, popcountFilterProg, capMixedCode, Cslib.Program.Code.map,
    Sum.elim, Function.comp_def, Sum.map]
  have e1 : ExecWithin (B := popcountFamily.toBasis .standard (some 0) (some w))
      w (.op (capMixedOp 0 w (.copy 4 5))) x (x.set 4 base) 1 := hfr ▸ ExecWithin.copy
  have e2 : ExecWithin (B := popcountFamily.toBasis .standard (some 0) (some w))
      w (.op (capMixedOp 0 w (.const 0 1))) (x.set 4 base) ((x.set 4 base).set 0 1) 1 :=
    ExecWithin.const (hw.trans_lt Nat.lt_two_pow_self)
  have e3 : ExecWithin (B := popcountFamily.toBasis .standard (some 0) (some w))
      w (.op (capMixedOp 0 w (.alu (.inl (.bin .add)) 5 ![5, 0])))
      ((x.set 4 base).set 0 1) (((x.set 4 base).set 0 1).set 5 (base + 1)) 1 :=
    ExecWithin.op (show (Op.alu (B := .standard) (.bin .add) 5 ![5, 0]).eval w
        ((x.set 4 base).set 0 1) = _ from by
      simp only [Op.eval, StandardOp.eval, BinOp.eval, StandardOp.arity, Data.set, Fin.isValue,
        Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Data.put, Fits, Option.bind_eq_bind, Option.bind_some]
      update_simp
      rw [hfr5]
      simp only [hfit', ↓reduceIte])
  have e4 : ExecWithin (B := popcountFamily.toBasis .standard (some 0) (some w))
      w (.op (capMixedOp 0 w (.const 0 0)))
      (((x.set 4 base).set 0 1).set 5 (base + 1))
      ((((x.set 4 base).set 0 1).set 5 (base + 1)).set 0 0) 1 :=
    ExecWithin.const (fits_zero w)
  refine ⟨_, e1.seq (e2.seq (e3.seq e4)), rfl,
    by
      simp only [Data.set_regs]
      update_simp,
    by
      simp only [Data.set_regs]
      update_simp,
    fun j => j.elim0⟩

private theorem filterRaw_init_exec {lo hi w base : ℕ} (hw : 1 ≤ w) (hdis : hi ≤ base)
    {x₁ : Data 6} (hx₁ : x₁.Bounded w) (hb : x₁.regs 4 = base) (hfr : x₁.regs 5 = base + 1) :
    ∃ ν₀ : PMF (LatentState (Fin (2 ^ (w - 1))) (Data 6)),
      ExecCodeDistAvoid lo hi w (capSubroutine 0 w popcountFilterProg).initSetup x₁
        (ν₀.map LatentState.data) 10 ∧
      (∃ d_m : Fin (2 ^ (w - 1)) → Data 6,
        (∀ m, (d_m m).Bounded w ∧ (d_m m).regs 4 = base ∧ (d_m m).mem base = m.val) ∧
        ν₀ = (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => ⟨m, d_m m⟩) ∧
      ∀ t ∈ ν₀.support, t.data.Bounded w ∧
        t.data.regs (capSubroutine 0 w popcountFilterProg).frontierReg = base + 1 ∧
        Modifies (Block.mk base 1).footprint x₁.mem t.data.mem := by
  obtain ⟨hed, hp⟩ := filter_initSetup_exec (lo := lo) (hi := hi) hw hdis hx₁ hb
  let d_m := fun m : Fin (2 ^ (w - 1)) => (((x₁.write base m.val).set 0 0).set 2 0 : Data 6)
  refine ⟨(PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => ⟨m, d_m m⟩,
    by simpa only [capSubroutine, PMF.map_comp, Function.comp_def, Fin.isValue] using hed,
    ⟨d_m, fun m => by
      obtain ⟨hpb, hp4, _, hpm, _⟩ := hp m
      exact ⟨hpb, hp4, hpm⟩, rfl⟩,
    fun t ht => ?_⟩
  rcases (PMF.mem_support_map_iff _ _ _).mp ht with ⟨m, _, rfl⟩
  obtain ⟨hpb, _, hp5, _, hpmod⟩ := hp m
  exact ⟨hpb, hp5.trans hfr, hpmod⟩

private theorem filterRaw_steps_exec {lo hi w base : ℕ} (hw : 1 ≤ w)
    (ops : List PopcountFilterOp) (ν₀ : PMF (LatentState (Fin (2 ^ (w - 1))) (Data 6)))
    (hval : (popcountFilterSpec w).ValidOpSeq ops)
    (hinv : ∃ d_m : Fin (2 ^ (w - 1)) → Data 6,
      (∀ m, (d_m m).Bounded w ∧ (d_m m).regs 4 = base ∧ (d_m m).mem base = m.val) ∧
      ν₀ = (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => ⟨m, d_m m⟩) :
    ∃ (ν_final : PMF (SeqOutcome (Fin (2 ^ (w - 1))) (popcountFilterSpec w).Result (Data 6)))
      (T_ops : ℝ≥0∞),
      ExecStepsAvoid (capSubroutine 0 w popcountFilterProg) (popcountFilterSpec w)
        (Fin (2 ^ (w - 1))) lo hi w base 1 filterEncode (filterDecode (w := w)) ops
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (popcountFilterSpec w).Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ ((0 : ℕ) : ℝ≥0∞) + ((ops.map (fun _ : PopcountFilterOp => (5 : ℕ))).sum : ℝ≥0∞) := by
  rcases hinv with ⟨d_m, hm, hν⟩
  subst hν
  obtain ⟨ν_fin, hst, hcon⟩ := filter_steps_avoid (lo := lo) (hi := hi) hw ops hval d_m hm
    (fun _ => [])
  simp only [List.nil_append] at hcon
  refine ⟨ν_fin, (5 * ops.length : ℕ), ?_, hcon, ?_⟩
  · rw [PMF.map_comp]
    exact hst
  · simp only [Nat.mul_comm, Nat.cast_mul, Nat.cast_ofNat, CharP.cast_eq_zero, List.map_const',
      List.sum_replicate, Nat.nsmul_eq_mul, zero_add, Std.le_refl]

private noncomputable def randPopcountFilterRaw (w base : ℕ) (hw : 1 ≤ w)
    (hfit : Fits w (base + 1)) :
    Randomized.ObliviousSequenceImpl.{0, 0, 0} (capSubroutine 0 w popcountFilterProg)
      (popcountFilterSpec w) w base Fin.elim0 where
  Latent := Fin (2 ^ (w - 1))
  space := 1
  spanTime := 4
  setupTime := 10
  initPotential := 0
  charge _ := 5
  initInv ν₀ := ∃ d_m : Fin (2 ^ (w - 1)) → Data 6,
    (∀ m, (d_m m).Bounded w ∧ (d_m m).regs 4 = base ∧ (d_m m).mem base = m.val) ∧
    ν₀ = (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => ⟨m, d_m m⟩
  encode := filterEncode
  decode := filterDecode
  bounded := fun ⟨d_m, hm, hν⟩ t ht => by
    subst hν
    rcases (PMF.mem_support_map_iff _ _ _).mp ht with ⟨m, _, rfl⟩
    exact (hm m).1
  clear_nodup := filterRaw_clear_nodup w
  params_not_clear j := j.elim0
  incCur_eval h1 hfit' := filterRaw_incCur_eval w h1 hfit'
  span_exec _ hfr _ := filterRaw_span_exec w base hw hfit hfr
  setup_exec hx₁ hb hfr _ _ :=
    let ⟨ν₀, hed, hinv, hp⟩ :=
      filterRaw_init_exec (lo := 0) (hi := 0) hw (Nat.zero_le _) hx₁ hb hfr
    ⟨ν₀, hed.toExecCodeDist, hinv, hp⟩
  steps_exec ops ν₀ hval hinv :=
    let ⟨ν_fin, T_ops, hst, hcon, hbd⟩ :=
      filterRaw_steps_exec (lo := 0) (hi := 0) hw ops ν₀ hval hinv
    ⟨ν_fin, T_ops, hst.mono_step ExecCodeDistAvoid.toExecCodeDist, hcon, hbd⟩

/-- Certified fixed-capacity oblivious randomized XOR-masked popcount filter over plain
`Basis.standard` with lookup tables confined within `extra w` overhead, under `wMin ≤ w` and
`Fits w (base + 1 + extra w)`, and with `O((max M 1) ^ δ)` space and build-time bounds whenever
`w ≤ logWidth Cw M` (`Cw = 0` gives `logWidth 0 M = 0`). -/
theorem randPopcountFilterFixed (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_span : ℕ) (extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (6 + rAux) 0),
      P'.input = (fun i => decide (i = Fin.castAdd rAux 0)) ∧
      P'.output = Fin.castAdd rAux 0 ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w base : ℕ}, wMin ≤ w → Fits w (base + 1 + extra w) →
        ∃ C' : Randomized.ObliviousSequenceImpl.{0, 0, 0} P' (popcountFilterSpec w) w base
            Fin.elim0,
          C'.space ≤ 1 + extra w ∧ C'.spanTime ≤ 4 + K_span ∧
          C'.setupTime ≤ (K : ℝ≥0∞) * 10 + 4 + build w + K_span ∧
          C'.initPotential = 0 ∧ (∀ o, C'.charge o = 5 * K) ∧
          (∀ x i, C'.encode (.query x) i = if i = Fin.castAdd rAux 0 then x else 0) ∧
          ∀ o regs, C'.decode o regs = some (regs P'.output) := by
  obtain ⟨rAux, wMin, K, C_bd, K_span, tabW, extra, build, P', _, _, hpin, hpout, _, htab,
    hbd_log, helim⟩ :=
    elimFriendly_fullWord_obliviousSequence popcountFamily
      (fun j => by
        fin_cases j
        exact popcountBitOp_fullWordFriendly)
      popcountFilterProg (by simp only [popcountFilterProg, Fin.isValue, Code.AllOps, Op.IsStandard,
        and_self])
      (fun j => j.elim0) Cw hδ
  have hpin' : P'.input = fun i => decide (i = Fin.castAdd rAux 0) := by
    rw [hpin]
    funext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simp only [Fin.addCases_left, popcountFilterProg, Fin.castAdd_inj]
    · rw [Fin.addCases_right]
      exact (decide_eq_false fun h => by
        have hv := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at hv
        omega).symm
  refine ⟨rAux, wMin, K, C_bd, K_span, extra, build, P', hpin', hpout, hbd_log, ?_⟩
  intro w base hwm hfit
  have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h0 => by
    have h0' : base + 1 + extra 0 < 2 ^ 0 := h0 ▸ hfit
    omega
  have htabw := htab w
  let C := randPopcountFilterRaw w (base + tabW w) hw (by fits)
  have hinit : OblivInitAvoid base (base + tabW w) C := fun hx₁ hb hfr _ _ =>
    filterRaw_init_exec (lo := base) (hi := base + tabW w) hw le_rfl hx₁ hb hfr
  have hsteps : OblivStepsAvoid base (base + tabW w) C := fun ops ν₀ hval hinv =>
    filterRaw_steps_exec (lo := base) (hi := base + tabW w) hw ops ν₀ hval hinv
  obtain ⟨C', _, hsp, hsn, hsu, hip, hch, hce, hcd⟩ :=
    helim C hwm
      (by simpa only [randPopcountFilterRaw, Fin.isValue, add_assoc, C] using hfit) hinit hsteps
  refine ⟨C', hsp, hsn, hsu, hip,
    (fun o => by simp only [hch o, randPopcountFilterRaw, Fin.isValue, Nat.mul_comm, C]),
    fun x i => ?_, fun o regs => by
      rcases o with ⟨_⟩
      rw [hcd, hpout]
      rfl⟩
  rw [hce]
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp only [Fin.addCases_left, randPopcountFilterRaw, filterEncode, Fin.castAdd_inj, C]
    fin_cases j
    · exact (ite_eq_left_iff.mpr fun h => absurd rfl h).symm
    all_goals exact (ite_eq_right_iff.mpr fun h => absurd h (by decide)).symm
  · simp only [Fin.addCases_right]
    exact (ite_eq_right_iff.mpr fun h => by
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at hv
      omega).symm

section NonVacuity

private example :
    (∃ r₁ r₂ : ℕ,
      [⟨PopcountFilterOp.query 3, ((3 : ℕ) ^^^ 5).bitIndices.length⟩,
       ⟨.query (3 ^^^ (2 ^ (4 - 1) - 1)), (((3 ^^^ (2 ^ (4 - 1) - 1)) ^^^ 5)).bitIndices.length⟩] =
        ([⟨.query 3, r₁⟩, ⟨.query (3 ^^^ (2 ^ (4 - 1) - 1)), r₂⟩] :
          List (Sigma (popcountFilterSpec 4).Result)) ∧ r₁ + r₂ = 4 - 1) ∧
    ∃ (w M : ℕ) (rAux K C_bd K_span : ℕ) (extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (6 + rAux) 0),
      P'.input = (fun i => decide (i = Fin.castAdd rAux 0)) ∧
      P'.output = Fin.castAdd rAux 0 ∧
      ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ∧
      ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ∧
      ∃ C' : Randomized.ObliviousSequenceImpl.{0, 0, 0} P' (popcountFilterSpec w) w 0
          Fin.elim0,
        C'.space ≤ 1 + extra w ∧ C'.spanTime ≤ 4 + K_span ∧
        C'.setupTime ≤ (K : ℝ≥0∞) * 10 + 4 + build w + K_span ∧ C'.initPotential = 0 ∧
          (∀ o, C'.charge o = 5 * K) ∧
          (∀ x i, C'.encode (.query x) i = if i = Fin.castAdd rAux 0 then x else 0) ∧
          ∀ o regs, C'.decode o regs = some (regs P'.output) := by
  obtain ⟨rAux, wMin, K, C_bd, K_span, extra, build, P', hpin, hpout, hbd_log, helim⟩ :=
    randPopcountFilterFixed 1 (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨w, hwm, hfit⟩ := exists_fits_sqrt wMin 1 (fun h => (hbd_log h).1)
  have hw_log : w ≤ logWidth 1 (2 ^ w) := by
    simp [logWidth, Nat.log_pow one_lt_two]
  obtain ⟨hex_bd, hb_bd⟩ := hbd_log hw_log
  have h1w : (1 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hex_r : ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
    (max_eq_left h1w) ▸ hex_bd
  have hb_r : ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
    (max_eq_left h1w) ▸ hb_bd
  obtain ⟨C', hsp, hsn, hsu, hip, hch, hce, hcd⟩ := helim (base := 0) hwm (by fits)
  let ν4 : PMF (List (Sigma (popcountFilterSpec 4).Result)) :=
    (PMF.uniformOfFintype (Fin (2 ^ (4 - 1)))).map fun m =>
      [PopcountFilterOp.query 3, .query (3 ^^^ (2 ^ (4 - 1) - 1))].map fun
        | .query x => (⟨.query x, (x ^^^ m.val).bitIndices.length⟩ :
            Sigma (popcountFilterSpec 4).Result)
  have hcon : (popcountFilterSpec 4).Contract
      [.query 3, .query (3 ^^^ (2 ^ (4 - 1) - 1))] ν4 := by
    dsimp only [popcountFilterSpec, ν4]
  have hm5 : (⟨5, by decide⟩ : Fin (2 ^ (4 - 1))) ∈
      (PMF.uniformOfFintype (Fin (2 ^ (4 - 1)))).support := by
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply, Fintype.card_fin]
    norm_num
  have hcomp := popcountFilterSpec_complementary_sum (w := 4) (x := 3) (by decide) hcon
    ((PMF.mem_support_map_iff _ _ _).mpr ⟨⟨5, by decide⟩, hm5, rfl⟩)
  exact ⟨hcomp, w, 2 ^ w, rAux, K, C_bd, K_span, extra, build, P', hpin, hpout, hex_r, hb_r,
    C', hsp, hsn, hsu, hip, hch, hce, hcd⟩

end NonVacuity

end Cslib.DataStructure.WordRAM.FourRussians
