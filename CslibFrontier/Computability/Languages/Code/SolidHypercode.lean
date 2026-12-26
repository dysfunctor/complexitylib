/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid
public import CslibFrontier.Computability.Languages.Code.UniformMaximal

/-!
# Solid hypercodes and solid uniform codes

Figure 7.2 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §7, p. 561] draws the
classes `𝓛_h ∩ 𝓛_solid` and `𝓛_u ∩ 𝓛_solid` below the hypercodes `𝓛_h`, the uniform codes `𝓛_u`
and the solid codes `𝓛_solid`, with the edges `𝓛_h ∩ 𝓛_solid ⊊ 𝓛_h`,
`𝓛_h ∩ 𝓛_solid ⊊ 𝓛_solid`, `𝓛_u ∩ 𝓛_solid ⊊ 𝓛_u` and `𝓛_u ∩ 𝓛_solid ⊊ 𝓛_h ∩ 𝓛_solid`; the
caption says that lines indicate proper inclusions. The classes consist of languages of nonempty
words (§6, pp. 553–555).

The inclusions hold by definition, together with `Cslib.Language.isHypercode_of_length_eq` for
`𝓛_u ⊆ 𝓛_h`. This module proves the properness of the four edges with binary witnesses, found
by an original search; the source gives none:

* `{00}` is a uniform code and a hypercode, but not a solid code, as `00` overlaps itself
  (`exists_isUniformCode_isHypercode_not_isSolid`; the edges into `𝓛_h` and `𝓛_u`);
* `{0011, 00101}` is a solid code but not a hypercode, as `0011` is a scattered subword of
  `00101` (`exists_isSolid_not_isHypercode`; the edge into `𝓛_solid`);
* `{00011, 010111}` is a solid hypercode but not a uniform code
  (`exists_isSolid_isHypercode_not_isUniformCode`; the edge between the two intersections).

## Main results

* `Cslib.Language.exists_isUniformCode_isHypercode_not_isSolid`
* `Cslib.Language.exists_isSolid_not_isHypercode`
* `Cslib.Language.exists_isSolid_isHypercode_not_isUniformCode`

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

/-- **[JurgensenKonstantinidis1997, Fig. 7.2, p. 561]** The inclusions
`𝓛_u ∩ 𝓛_solid ⊆ 𝓛_u` and `𝓛_h ∩ 𝓛_solid ⊆ 𝓛_h` are proper: `{00}` is a uniform code and a
hypercode, but not a solid code. -/
theorem exists_isUniformCode_isHypercode_not_isSolid :
    ∃ K : Set (List Bool), IsUniformCode K ∧ IsHypercode K ∧ ¬IsSolid K :=
  ⟨(({[false, false]} : Finset (List Bool)) : Set (List Bool)),
    ⟨2, by norm_num, fun w hw => by simp_all⟩, by decide, by decide⟩

/-- **[JurgensenKonstantinidis1997, Fig. 7.2, p. 561]** The inclusion `𝓛_h ∩ 𝓛_solid ⊆ 𝓛_solid`
is proper: `{0011, 00101}` is a solid code but not a hypercode. -/
theorem exists_isSolid_not_isHypercode : ∃ K : Set (List Bool), IsSolid K ∧ ¬IsHypercode K :=
  ⟨(({[false, false, true, true], [false, false, true, false, true]} : Finset (List Bool)) :
    Set (List Bool)), by decide, by decide⟩

/-- **[JurgensenKonstantinidis1997, Fig. 7.2, p. 561]** The inclusion
`𝓛_u ∩ 𝓛_solid ⊆ 𝓛_h ∩ 𝓛_solid` is proper: `{00011, 010111}` is a solid hypercode but not a
uniform code. -/
theorem exists_isSolid_isHypercode_not_isUniformCode :
    ∃ K : Set (List Bool), IsSolid K ∧ IsHypercode K ∧ ¬IsUniformCode K := by
  refine ⟨(({[false, false, false, true, true], [false, true, false, true, true, true]} :
    Finset (List Bool)) : Set (List Bool)), by decide, by decide, ?_⟩
  rintro ⟨n, -, h⟩
  have h₁ := h [false, false, false, true, true] (by simp)
  have h₂ := h [false, true, false, true, true, true] (by simp)
  simp only [List.length_cons, List.length_nil] at h₁ h₂
  omega

end Cslib.Language
