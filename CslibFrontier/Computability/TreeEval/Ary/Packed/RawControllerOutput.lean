/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerNative
public import CslibFrontier.Computability.TreeEval.Ary.Packed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space

/-!
# Native decoding of a raw packed register

The value width, chunk width, modulus, chunk count and target register are runtime binary
naturals. A storage guard bounds the output length by the actual padded bank encoding before
any output loop runs. Decoding reads binary digits directly; it never constructs `2^m`.
The semantic statements distinguish decoding a register from obtaining the root value: the
latter requires that the masking procedure started with a zero target and coefficient one.
-/

public section

namespace Cslib.TreeEval.Ary.Packed.RawController.Output

open Turing MultiTapeTM ComputableInSpaceWithOutput Cslib.BitString

/-- Runtime dimensions and target register for decoding a raw packed register. -/
@[ext]
structure Params where
  /-- Number of output bits `b`. -/
  valueWidth : ℕ
  /-- Number of bits packed per field chunk `m`. -/
  chunkWidth : ℕ
  /-- Field modulus `p`. -/
  modulus : ℕ
  /-- Number of field chunks per register `r`. -/
  chunkCount : ℕ
  /-- Target register index `t`. -/
  target : ℕ
  deriving Inhabited

/-- Binary register-decoding parameters `(valueWidth, chunkWidth, modulus, chunkCount, target)`,
framing the first four fields. -/
enc_structure encParams : Params where
  valueWidth : encNat, chunkWidth : encNat, modulus : encNat, chunkCount : encNat, target : encNat

/-- Runtime decoding parameters and the flat physical register bank. -/
@[ext]
structure Args where
  /-- Decoding dimensions and target register. -/
  params : Params
  /-- Flat padded register bank. -/
  bank : List ℕ
  deriving Inhabited

/-- Every parameter is binary (framed as a group); the bank retains the raw controller's framed
cell encoding. -/
enc_structure encArgs : Args where
  params : encParams, bank : (encList encNat)

/-- Check output capacity and field-width payment using the actual input bank. No exponential
is computed, including on rejected inputs. -/
@[expose] def valid (q : Args) : Bool :=
  decide (0 < q.params.chunkWidth) && decide (q.params.chunkWidth ≤ q.params.modulus.size) &&
    decide (q.params.valueWidth ≤ q.params.chunkCount * q.params.chunkWidth) &&
    decide (q.params.chunkCount ≤ q.bank.length) &&
    q.bank.all (fun v => decide (q.params.modulus ≤ v))

/-- One bit of the selected register, reduced in the runtime field before digit access. -/
@[expose] def bit (q : Args) (j : ℕ) : Bool :=
  (q.bank.getD (q.params.target * q.params.chunkCount + j / q.params.chunkWidth) 0 %
    q.params.modulus).testBit (j % q.params.chunkWidth)

private def count (q : Args) : ℕ := if valid q then q.params.valueWidth else 0

private structure Work where
  args : Args
  index : ℕ
  out : List Bool

private instance : Inhabited Work := ⟨⟨default, 0, []⟩⟩

private enc_structure encWork : Work where
  args : encArgs, index : encNat, out : (encList encBool)

private def step (s : Work) : Work := ⟨s.args, s.index + 1, s.out ++ [bit s.args s.index]⟩

/-- Rejected inputs return the empty word. Accepted inputs stream exactly `b` output bits. -/
@[expose] def decode (q : Args) : List Bool :=
  if valid q then List.ofFn (fun j : Fin q.params.valueWidth => bit q j) else []

private theorem iterate_step (q : Args) (j : ℕ) (out : List Bool) (n : ℕ) :
    step^[n] ⟨q, j, out⟩ =
      ⟨q, j + n, out ++ (List.range n).map (fun i => bit q (j + i))⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [step, List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
      Nat.add_assoc]

/-- The executable loop has the ordinary coordinatewise register-decoding semantics. -/
theorem decode_eq (q : Args) (hq : valid q = true) :
    decode q = List.ofFn (fun j : Fin q.params.valueWidth => bit q j) := by
  simp only [decode, hq, ↓reduceIte]

private theorem decode_eq_loop (q : Args) :
    decode q = ((step^[count q]) ⟨q, 0, []⟩).out := by
  rw [iterate_step]
  by_cases hq : valid q = true
  · simp only [decode, count, hq, ↓reduceIte, Nat.zero_add, List.nil_append]
    exact List.ext_getElem (by simp) fun _ _ _ => by simp
  · simp [decode, count, hq]

/-- The guard charges every output bit to the actual encoded padded cells. -/
private theorem count_le_encoding (q : Args) : count q ≤ (encList encNat q.bank).length := by
  by_cases h : valid q = true
  · have hs : 0 < q.params.chunkWidth ∧ q.params.chunkWidth ≤ q.params.modulus.size ∧
        q.params.valueWidth ≤ q.params.chunkCount * q.params.chunkWidth ∧
        q.params.chunkCount ≤ q.bank.length ∧
        ∀ v ∈ q.bank, q.params.modulus ≤ v := by
      simpa only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] using h
    have hw := padded_width_le_encoding q.params.modulus q.bank hs.2.2.2.2
    rw [length_encNat_eq_size] at hw
    have hm := Nat.mul_le_mul hs.2.2.2.1 hs.2.1
    simp only [count, h, ↓reduceIte]
    exact hs.2.2.1.trans (hm.trans hw)
  · simp [count, h]

private theorem valid_inSpace :
    ComputableInSpaceWithOutput valid encArgs encBool (fun q => (encArgs q).length) := by
  have :
    ComputableInSpaceWithOutput (fun q : Args => q.bank.all fun v => decide (q.params.modulus ≤ v))
      encArgs encBool (fun q => (encArgs q).length) :=
    budget_comp_linear bankPadding_inSpace
      (by space : ComputableInSpaceWithOutput (fun q : Args => (q.params.modulus, q.bank))
        encArgs (encProd encNat (encList encNat)) fun q => (encArgs q).length)
  space [valid]

private theorem step_inSpace :
    ComputableInSpaceWithOutput step encWork encWork (fun s => (encWork s).length) := by
  space [step, bit]

/-- Uniform native work space is linear in the actual binary arguments, including the output
word. No finite lookup on banks and no list of bit indices is used by the certificate. -/
theorem decode_inSpace :
    ComputableInSpaceWithOutput decode encArgs (encList encBool) (fun q => (encArgs q).length) := by
  have hn : ComputableInSpaceWithOutput count encArgs encNat (fun q => (encArgs q).length) := by
    have := valid_inSpace
    space [count]
  have hinit : ComputableInSpaceWithOutput (fun q : Args => (⟨q, 0, []⟩ : Work)) encArgs encWork
      (fun q => (encArgs q).length) := by space
  have hstate (q : Args) (i : ℕ) (hi : i ≤ count q) :
      (encWork (step^[i] ⟨q, 0, []⟩)).length ≤ 16 * ((encArgs q).length + 1) := by
    rw [iterate_step]
    have hn := count_le_encoding q
    have hl := encArgs_bank_length_le q
    have hc := length_encNat_le_self i
    have hout : (encList encBool ((List.range i).map (fun j => bit q j))).length =
        3 * i := by
      simp [length_encList, List.map_map, Function.comp_def, encBool_apply, Nat.mul_comm]
    simp only [encWork_apply, encWorkFields, length_encProd, Nat.zero_add, List.nil_append] at ⊢
    rw [hout]
    omega
  have hloop := ComputableInSpaceWithOutput.iterate hn hinit step_inSpace
    (Q := fun q => 16 * ((encArgs q).length + 1))
    (B := fun q => 16 * ((encArgs q).length + 1)) hstate hstate
  refine (encWork_out_budget hloop).weaken ?_ |>.of_enc_eq ?_
  · refine .of_le_linear 128 128 fun q => ?_
    -- The iteration combinator separately charges only the binary loop bound.
    have hb' := (length_encNat_mono (count_le_encoding q)).trans
      (length_encNat_le_self (encList encNat q.bank).length)
    have hl := encArgs_bank_length_le q
    dsimp only [count] at hb' ⊢
    omega
  · intro q
    exact congrArg (encList encBool) (decode_eq_loop q)

/-- A raw register agrees with the existing unpacking map whenever its reduced cells equal
those chunks. This is a register statement and makes no claim about dirty target contents. -/
theorem bit_eq_unpackBits {b m p r t : ℕ} (hb : b ≤ r * m) (hm : 0 < m)
    (bank : List ℕ) (v : Fin r → Fin (2 ^ m))
    (hbank : ∀ i : Fin r, bank.getD (t * r + i) 0 % p = (v i).val) (j : Fin b) :
    bit ⟨⟨b, m, p, r, t⟩, bank⟩ j = unpackBits hb v j := by
  have hj : j.val < r * m := j.isLt.trans_le hb
  have hdiv : j.val / m < r := (Nat.div_lt_iff_lt_mul hm).mpr hj
  change (bank.getD (t * r + j.val / m) 0 % p).testBit (j.val % m) = _
  rw [hbank ⟨j.val / m, hdiv⟩]
  change _ = (equivFin m).symm (v ((finProdFinEquiv.symm (Fin.castLE hb j)).1))
    ((finProdFinEquiv.symm (Fin.castLE hb j)).2)
  rw [equivFin_symm_apply]
  rfl

/-- A supplied register containing packed chunks decodes to the original Boolean word. -/
theorem decode_packBits {b m p r t : ℕ} (hb : b ≤ r * m) (hm : 0 < m)
    (bank : List ℕ) (v : Fin b → Bool)
    (hvalid : valid ⟨⟨b, m, p, r, t⟩, bank⟩ = true)
    (hbank : ∀ i : Fin r, bank.getD (t * r + i) 0 % p = (packBits hb v i).val) :
    decode ⟨⟨b, m, p, r, t⟩, bank⟩ = List.ofFn v := by
  rw [decode_eq _ hvalid]
  congr 1 with j : 1
  rw [bit_eq_unpackBits hb hm bank (packBits hb v) hbank j, unpackBits_packBits]

/-- The canonical physical bank decodes any target that actually contains the packed word. -/
theorem decode_ofRegs {b m p d r : ℕ} [NeZero p] (hb : b ≤ r * m) (hm : 0 < m)
    (halphabet : 2 ^ m ≤ p)
    (S : Ary.State (ZMod p) d r) (t : Fin (d + 1)) (v : Fin b → Bool)
    (htarget : ∀ i, S t i = ((packBits hb v i).val : ZMod p)) :
    decode ⟨⟨b, m, p, r, t.val⟩, ofRegs S⟩ = List.ofFn v := by
  have hwidth : m ≤ p.size := by
    have hw := Nat.size_le_size halphabet
    rw [Nat.size_pow] at hw
    omega
  have hrows : r ≤ (d + 1) * r := by nlinarith
  have hvalid : valid ⟨⟨b, m, p, r, t.val⟩, ofRegs S⟩ = true := by
    simp only [valid, hm, hwidth, hb, decide_true, Bool.true_and, length_ofRegs, hrows]
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    simp
  apply decode_packBits hb hm (ofRegs S) v hvalid
  intro i
  have hv := congrArg ZMod.val (congrFun (congrFun (toRegs_ofRegs S) t) i)
  have hlt := (packBits hb v i).isLt.trans_le halphabet
  simpa only [toRegs, htarget, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, index,
    Nat.mul_comm r t.val, Nat.add_comm i.val (t.val * r)] using hv

/-- After a coefficient-one masking computation with an initially zero target, the actual
padded target decodes to the root word. Other registers may start dirty. The zero-target
hypothesis is essential: a general dirty target stores its mask plus the root encoding. -/
theorem decode_procWith_zero_target {b m p d r height : ℕ} [Fact p.Prime]
    (hb : b ≤ r * m) (hm : 0 < m) (halphabet : 2 ^ m ≤ p)
    (h : Fin (2 ^ m) ↪ ZMod p) (hcast : ∀ a, h a = (a.val : ZMod p))
    (hD : d * r * (Fintype.card (Fin (2 ^ m)) - 1) < Fintype.card (ZMod p) - 1)
    (T : Ary.Tree d b height) (S : Ary.State (ZMod p) d r) (t : Fin (d + 1))
    (hzero : S t = 0) :
    decode ⟨⟨b, m, p, r, t.val⟩, ofRegs
      (Ary.procWith (fun v i => h (packBits hb v i))
        (gateExtension h (packBits hb) (unpackBits hb)) (units p) T 1 t S)⟩ =
      List.ofFn T.eval := by
  classical
  apply decode_ofRegs hb hm halphabet _ t T.eval
  intro i
  unfold units
  rw [procWith_gateExtension_eq h (packBits hb) (unpackBits hb)
    (unpackBits_packBits hb) hD TreeEval.Iter.nodup_zmodUnits TreeEval.Iter.mem_zmodUnits]
  simp only [Function.update_self, hzero, one_smul, zero_add, hcast]

/-- With the library's selected packed field and chunk parameters, a zero-target masking run
returns a physical register whose native decoder yields exactly the root's Boolean word.
All non-target initial registers may be dirty. This does not construct the run's suppliers. -/
theorem decode_packed_procWith_zero_target {d b height : ℕ} (hd : 0 < d) (hb : 0 < b)
    (T : Ary.Tree d b height)
    (S : Ary.State (ZMod (fieldModulus d b)) d (chunkCount d b))
    (t : Fin (d + 1)) (hzero : S t = 0) :
    letI : Fact (fieldModulus d b).Prime := ⟨fieldModulus_prime d b⟩
    decode ⟨⟨b, chunkWidth d b, fieldModulus d b, chunkCount d b, t.val⟩, ofRegs
      (Ary.procWith
        (fun v i => alphabetEmbedding hd hb (packBits (le_chunkCount_mul hd hb) v i))
        (gateExtension (alphabetEmbedding hd hb) (packBits (le_chunkCount_mul hd hb))
          (unpackBits (le_chunkCount_mul hd hb)))
        (units (fieldModulus d b)) T 1 t S)⟩ = List.ofFn T.eval := by
  let : Fact (fieldModulus d b).Prime := ⟨fieldModulus_prime d b⟩
  apply decode_procWith_zero_target (le_chunkCount_mul hd hb) (chunkWidth_pos hd hb)
    (alphabetSize_lt hd hb).le (alphabetEmbedding hd hb) (fun _ => rfl) _ T S t hzero
  simpa only [Fintype.card_fin, ZMod.card, gateDegree] using gateDegree_lt d b

end Cslib.TreeEval.Ary.Packed.RawController.Output
