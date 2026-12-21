module

public import Schinzel.CoverLaurentPull

@[expose] public section

/-!
# Primitivity of the plane model

A common factor in the coefficient ring would be a Laurent unit.
As the model has no factor x, this forces the common factor to be
a nonzero constant. Thus the nonvanishing criterion at every fibre
follows from the hypotheses on the torus.
-/

namespace Schinzel
open Polynomial

variable {K : Type*} [Field K] {F : Polynomial (K[X])}

/-- The cover of order one is the original equation. -/
theorem fibre_of_cover_one {B : ℕ}
    (hi : Irreducible (bivariateLaurent (coverPoly (B % 1) 1 F))) :
    Irreducible (bivariateLaurent F) := by
  rwa [Nat.mod_one, coverPoly, pow_zero, map_one, one_mul, pow_one, comp_X] at hi

/-- A Laurent irreducible of positive outer degree with no factor x or y
has relatively prime coefficients in K[x]. -/
theorem fibre_laurent_primitive
    (hi : Irreducible (bivariateLaurent F)) (hx : ¬ C X ∣ F)
    (h0 : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree) : F.IsPrimitive := by
  intro d hdv
  have hd0 : d.coeff 0 ≠ 0 := by
    intro h
    exact hx ((_root_.map_dvd C (X_dvd_iff.mpr h)).trans hdv)
  have hd' : d ≠ 0 := by rintro rfl; simp at hd0
  obtain ⟨g, hg⟩ := hdv
  have hg0 : g.coeff 0 ≠ 0 := by
    rw [hg, coeff_C_mul] at h0
    exact right_ne_zero_of_mul h0
  have hg' : ¬ IsUnit (bivariateLaurent g) := by
    rw [hg, natDegree_C_mul hd'] at hd
    exact fun hu => hd.ne' (bivariateLaurent_unit_degree hg0 hu)
  have hu := (hi.isUnit_or_isUnit ((congrArg bivariateLaurent hg).trans
    (map_mul bivariateLaurent _ _))).resolve_right hg'
  have h := hu.map (spec ![((0 : ℕ) : ℤ), 1])
  rw [spec_bivariateLaurent, planeSpecialize, eval_C] at h
  exact isUnit_iff_dvd_one.mpr ((RankOne.toLaurent_dvd_iff hd0).mp h.dvd)

end Schinzel
