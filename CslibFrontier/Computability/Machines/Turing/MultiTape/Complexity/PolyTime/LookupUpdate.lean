/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Foundations.Data.List.LookupUpdate
public import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time association-list upsert and encoded-length bounds

Companion to `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup`
mirroring `CslibFrontier.Foundations.Data.List.LookupUpdate`: certifies polynomial-time
computability of `Cslib.ForMathlib.List.upsertAssoc` on framed association lists and records exact
encoded-length identities for hits and misses together with a lookup-value length bound.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.upsertAssoc_with`: polynomial-time in-place upsert on a
  framed association list for computed keys, values, and lists.
* `Turing.MultiTapeTM.length_encList_upsertAssoc_of_some`,
  `Turing.MultiTapeTM.length_encList_upsertAssoc_of_none`: exact framed-list length balance on a
  matching key and exact appended length on a missing key.
* `Turing.MultiTapeTM.length_le_encList_of_lookup_some`: any encoded value returned by `List.lookup`
  is no longer than the framed association list.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Polynomial-time in-place association-list update (`Cslib.ForMathlib.List.upsertAssoc`) for
computed keys, values, and framed lists, registered as a `@[program_certificate]`. -/
@[program_certificate hlist]
theorem upsertAssoc_with {γ K V : Type} [DecidableEq K]
    {encIn : γ ↪ List Bool} {encK : K ↪ List Bool} {encV : V ↪ List Bool}
    {key : γ → K} {val : γ → V} {list : γ → List (K × V)}
    (hkey : ComputableInPolyTime key encIn encK)
    (hval : ComputableInPolyTime val encIn encV)
    (hlist : ComputableInPolyTime list encIn (encList (encProd encK encV))) :
    ComputableInPolyTime (fun x => Cslib.ForMathlib.List.upsertAssoc (key x) (val x) (list x))
      encIn (encList (encProd encK encV)) := by
  let encE := encProd encK encV
  have hidx : ComputableInPolyTime (fun x => (list x).findIdx fun e => e.1 == key x)
      encIn encUnary :=
    findIdxWithInput hlist (beq (snd encIn encE).fst' (hkey.comp (fst encIn encE)))
  have hpair : ComputableInPolyTime (fun x => (key x, val x)) encIn encE := hkey.prod hval
  have hset := listSetWithInput encE hlist hidx hpair
  have happ := listAppend' hlist (cons' hpair (const []))
  have hlt : ComputableInPolyTime
      (fun x => decide ((list x).findIdx (fun e => e.1 == key x) < (list x).length))
      encIn encBool := by polytime
  exact (ite_decide hlt hset happ).of_enc_eq fun x =>
    congrArg _ (Cslib.ForMathlib.List.upsertAssoc_eq_findIdx (key x) (val x) (list x))

end Turing.MultiTapeTM.ComputableInPolyTime

namespace Turing.MultiTapeTM

/-- Exact encoded-length balance when `Cslib.ForMathlib.List.upsertAssoc` replaces the first entry
matching `k` in a framed association list. -/
theorem length_encList_upsertAssoc_of_some {K V : Type} [BEq K] [LawfulBEq K] [DecidableEq K]
    (enc : K × V ↪ List Bool) {xs : List (K × V)} {k : K} {v : V} (v' : V)
    (h : xs.lookup k = some v) :
    (encList enc (Cslib.ForMathlib.List.upsertAssoc k v' xs)).length + 2 * (enc (k, v)).length =
      (encList enc xs).length + 2 * (enc (k, v')).length := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k', u⟩
    by_cases hk : k' = k
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp only [Cslib.ForMathlib.List.upsertAssoc, ↓reduceIte, length_encList, List.map_cons,
        List.sum_cons]
      omega
    · have hne : (k == k') = false := beq_false_of_ne (Ne.symm hk)
      simp only [List.lookup_cons, hne] at h
      have hrec := ih h
      simp only [Cslib.ForMathlib.List.upsertAssoc, hk, ↓reduceIte, length_encList, List.map_cons,
        List.sum_cons] at hrec ⊢
      omega

/-- Exact encoded length when `Cslib.ForMathlib.List.upsertAssoc` appends a missing key `k` to a
framed association list. -/
theorem length_encList_upsertAssoc_of_none {K V : Type} [BEq K] [LawfulBEq K] [DecidableEq K]
    (enc : K × V ↪ List Bool) {xs : List (K × V)} {k : K} (v' : V) (h : xs.lookup k = none) :
    (encList enc (Cslib.ForMathlib.List.upsertAssoc k v' xs)).length =
      (encList enc xs).length + 2 * (enc (k, v')).length + 1 := by
  have hnm : k ∉ xs.map Prod.fst := by
    intro hm
    obtain ⟨⟨k', u⟩, hmem, rfl⟩ := List.mem_map.mp hm
    simpa using List.lookup_eq_none_iff.mp h (k', u) hmem
  rw [Cslib.ForMathlib.List.upsertAssoc_eq_append_of_notMem k v' xs hnm]
  simp only [length_encList, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

/-- The encoded value of any entry returned by `List.lookup` is no longer than the framed
association list. -/
theorem length_le_encList_of_lookup_some {K V : Type} [BEq K] [LawfulBEq K]
    (encK : K ↪ List Bool) (encV : V ↪ List Bool)
    {xs : List (K × V)} {k : K} {v : V} (h : xs.lookup k = some v) :
    (encV v).length ≤ (encList (encProd encK encV) xs).length := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  refine le_trans ?_ (length_le_encList_of_mem (encProd encK encV)
    (List.mem_append_right l₁ (List.mem_cons_self (a := (k, v)) (l := l₂))))
  enc_len

end Turing.MultiTapeTM
