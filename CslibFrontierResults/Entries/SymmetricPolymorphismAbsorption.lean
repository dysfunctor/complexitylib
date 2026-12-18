/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.SymmetricAlgebra
import CslibFrontier.Logics.Polymorphism.SymmetricAbsorption

/-!
# Collected results: symmetric-operation algebras and Barto–Kozik absorption
-/

register_result "symmetric-algebra-congruences-and-loops" where
  title := "Simple quotients by maximal congruences, digraph loops, and triviality of finite \
    quasigroups for symmetric-operation algebras"
  topic := "structural complexity"
  sources := [
    { paper := BurrisSankappanavar1981,
      theorem := "Chapter II §8 Definition 8.8 and Theorem 8.9 (simple quotients iff maximal \
        congruences; using §6 Theorem 6.20 Correspondence Theorem)",
      locator := "Millennium Edition 2012 update PDF (univ-algebra2012.pdf), Ch. II §6 \
        Theorem 6.20 printed p. 49 (PDF p. 63) and §8 Definition 8.8 & Theorem 8.9 printed \
        p. 59 (PDF p. 73)" },
    { paper := KunODonnellTamakiYoshidaZhou2012,
      theorem := "Theorem 1.2 (item 5: symmetric polymorphisms of every arity) and Section 2.3",
      locator := "Author PDF (width1.pdf), Section 1.1 Theorem 1.2 p. 3 and Section 2.3 pp. 5–6" },
    { paper := BartoKozik2012,
      theorem := "Section 1.2 (universal algebra preliminaries) and Section 3.1 (smooth digraph, \
        loop, cycle, and fence terminology)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 1.2 pp. 4–5 and Section 3.1 \
        pp. 14–15" }
  ]
  theorems := [
    Cslib.Logic.Polymorphism.SymCong.isSimple_quotAlg_iff_isMaxCong,
    Cslib.Logic.Polymorphism.SymCong.exists_maxCong_of_nontrivial,
    Cslib.Logic.Polymorphism.exists_diag_of_outdeg_pos,
    Cslib.Logic.Polymorphism.exists_diag_of_indeg_pos,
    Cslib.Logic.Polymorphism.subsingleton_of_quasigroup
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked all five theorems and opened SymAlg, SymCong, \
    IsSimple, IsMaxCong, and pushQuot against BurrisSankappanavar1981 Millennium Edition 2012 \
    PDF (https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf, SHA-256 \
    73b9caad, Ch. II §6 Thm 6.20 p. 49 / PDF p. 63 & §8 Def. 8.8, Thm 8.9 p. 59 / PDF p. 73), \
    KunODonnellTamakiYoshidaZhou2012 (https://www.cs.cmu.edu/~odonnell/papers/width1.pdf, \
    SHA-256 4b3c515b, §1.1 Thm 1.2 p. 3 & §2.3 pp. 5–6), and BartoKozik2012 LMCS PDF \
    arXiv:1201.0557v3 (https://arxiv.org/pdf/1201.0557v3.pdf, SHA-256 f367c162, §1.2 pp. 4–5 & \
    §3.1 pp. 14–15). Springer 1981 print and ITCS 2012 paginations were not inspected."
  scope := "For idempotent universal algebras SymAlg α equipped with symmetric \
    (permutation-invariant) operations of every positive arity r > 0 (by Kun et al. \
    Theorem 1.2, items 5 and 6, the idempotent polymorphism algebras of CSPs decided by the basic \
    LP relaxation; that theorem also lists width 1 as equivalent, which is false, since width 1 \
    needs totally symmetric polymorphisms), proves the maximal-congruence \
    characterization of nontrivial simple quotients \
    (isSimple_quotAlg_iff_isMaxCong, matching Burris–Sankappanavar Ch. II Theorem 8.9 under the \
    nontrivial-simple convention), existence of maximal congruences on finite nontrivial SymAlgs \
    (exists_maxCong_of_nontrivial), and three SymAlg-specific specializations using the smooth \
    digraph/loop/cycle/fence terminology of BartoKozik2012 §1.2 and §3.1 (false for general \
    Taylor algebras): existence of a diagonal loop in every nonempty finite subalgebra digraph \
    with positive out-degree or in-degree (exists_diag_of_outdeg_pos, exists_diag_of_indeg_pos), \
    and triviality of every finite quasigroup quotient (subsingleton_of_quasigroup)."

register_result "symmetric-algebra-absorption-theorem" where
  title := "Barto–Kozik Absorption Theorem and (2, 3)-absorption-freeness closure for finite \
    symmetric-operation algebras"
  topic := "structural complexity"
  sources := [
    { paper := BartoKozik2012,
      theorem := "Section 2.1 Definitions 2.1–2.2 and Section 2.2 Theorem 2.11 (Absorption \
        Theorem, forward direction of Theorem 2.3 specialized to finite symmetric-operation \
        algebras SymAlg)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 2.1 pp. 7–8 and Section 2.2 \
        Theorem 2.11 pp. 11–12" },
    { paper := KunODonnellTamakiYoshidaZhou2012,
      theorem := "Theorem 1.2 (item 5: symmetric polymorphisms of every arity)",
      locator := "Author PDF (width1.pdf), Section 1.1 Theorem 1.2 p. 3 and Section 2.3 pp. 5–6" }
  ]
  theorems := [
    Cslib.Logic.Polymorphism.left_center_ternary_absorbing_of_no_binabs,
    Cslib.Logic.Polymorphism.subdirect_linked_eq_univ,
    Cslib.Logic.Polymorphism.IsAbsFree23.prod,
    Cslib.Logic.Polymorphism.IsAbsFree23.pi
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked all four theorems and opened IsAbsorbingInBy, \
    IsAbsorbingBy, IsAbsorbing, IsBinAbsFree, and IsAbsFree23 against BartoKozik2012 LMCS PDF \
    arXiv:1201.0557v3 (https://arxiv.org/pdf/1201.0557v3.pdf, SHA-256 f367c162, §2.1 Defs \
    2.1–2.2 & Thm 2.3 pp. 7–8, §2.2 Thm 2.11 pp. 11–12) and KunODonnellTamakiYoshidaZhou2012 \
    (https://www.cs.cmu.edu/~odonnell/papers/width1.pdf, SHA-256 4b3c515b, §1.1 Thm 1.2 p. 3 & \
    §2.3 pp. 5–6). ITCS 2012 proceedings pagination was not inspected."
  scope := "Specialized to finite idempotent symmetric-operation algebras SymAlg (basic-LP \
    polymorphism algebras rather than arbitrary locally finite Taylor varieties as in \
    full Barto–Kozik Theorem 2.3 / Theorem 2.11; the converse direction of Theorem 2.3 is not \
    formalized). Proves the SymAlg-specific sharpening that every left center of a left-total \
    subalgebra relation into a binary-absorption-free algebra is ternary absorbing \
    (left_center_ternary_absorbing_of_no_binabs, sharpening general-arity absorption to arities \
    2 and 3 via the symmetric binary operation), whence every linked subdirect subalgebra \
    relation between finite (2, 3)-absorption-free SymAlgs is full (subdirect_linked_eq_univ), \
    and the SymAlg-specific closure of IsAbsFree23 under binary and finite indexed products \
    (IsAbsFree23.prod, IsAbsFree23.pi)."
