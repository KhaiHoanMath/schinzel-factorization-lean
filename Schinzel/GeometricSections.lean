module

public import Schinzel.RationalRamification

@[expose] public section

/-!
# Separate the rational arithmetic input from the choice of sections

A section may depend on the direction. The ambient equation specializes
to the original equation up to a Laurent unit, so its coefficient height
is bounded automatically. The smaller plane equation need only carry
the nontorsion part. No estimate on its coefficients is needed.
-/

namespace Schinzel
open Polynomial Real

variable {K : Type*} [Field K] [NumberField K] {r n : ℕ} {J : Laurent K r}

/-- The geometric part of the reduction. Neither a discriminant nor a
height inequality occurs in the definition. The constants C and T
may depend on the given Laurent polynomial. -/
def GeometricSections (J : Laurent K r) : Prop :=
  ∃ (C : ℕ) (T : ℝ), 1 ≤ C ∧ 0 < T ∧
    Outside (fun a => coordGcd a = 1 → StableAlong J a →
      ∃ (f : K[X]) (F G : Polynomial (K[X])) (B L m Q : ℕ),
        f.coeff 0 ≠ 0 ∧ Associated (core (spec a J)) f.toLaurent ∧
        Associated (spec a J) (planeSpecialize B G).toLaurent ∧
        PlaneData F G f B L m f.natDegree ∧ ¬ Polynomial.C X ∣ F ∧
        (∀ j, 0 < j → j ≤ Q → Irreducible (bivariateLaurent (coverPoly (B%j) j F))) ∧
        PlaneRange m B L Q ∧ m*B ≤ C*radius a ∧ log (radius a) ≤ T * log Q)

/-- In rank two the original equation, after a change of exponents,
serves as both the ambient equation and its distinguished factor. -/
theorem geometricSections_plane {F : Laurent K 2} (hi : Irreducible F) (hr : FullRank F) :
    GeometricSections F := by
  obtain ⟨C,hc,hm⟩ := binary_model hi hr
  obtain ⟨_, _, hw⟩ := hr.core_width (by decide) hi
  have hn : Outside (fun a => spec a F ≠ 0) := ⟨collisionSet F, fun _ => spec_ne_zero hi.ne_zero⟩
  refine ⟨C,10000,hc,by norm_num,(hm.and (hn.and hw)).mono ?_⟩
  rintro a ⟨ha,hne,f,hf,he,_⟩ hg hs
  obtain ⟨G,B,L,Q,h0,hx,hp,hb,hmB,hQ,R,hst,hspec⟩ := ha hg hs
  have hB : 0 < B :=
    (Nat.mul_pos R.L_pos (pow_pos (by have := R.Q_min; omega) _)).trans_le R.gap
  have hgap : L < B := lt_of_lt_of_le (show L < 2*L by have := R.L_pos; omega)
    (R.scale hp hB).gap
  have hG : G ≠ 0 := fun e => h0 (by rw [e, coeff_zero])
  have hdiv : f ∣ planeSpecialize B G :=
    (RankOne.toLaurent_dvd_iff hf).mp (he.symm.dvd.trans ((isCore_core hne).dvd.trans hspec.dvd))
  exact ⟨f,G,G,B,L,G.natDegree,Q,hf,he,hspec,
    ⟨h0,dvd_rfl,hG,rfl,hp,hb,hgap,hdiv,rfl⟩,hx,
    fun j hj _ => hst.cyclic_cover_laurent hj (Nat.div_add_mod B j).symm,R,hmB,hQ⟩

theorem GeometricSections.sections (hr : 2 ≤ r) (h : GeometricSections J)
    (hd : LineDiscriminants J) :
    Outside (fun a => coordGcd a = 1 → StableAlong J a →
      ∃ f : K[X], f.coeff 0 ≠ 0 ∧ Associated (core (spec a J)) f.toLaurent ∧ PlaneSection f 0) := by
  obtain ⟨C,T,hC,hT,h⟩ := h
  obtain ⟨A,_,hA⟩ := spec_coefficientHeight_bound J
  have hl := outside_radius hr (section_loss (K := K) hC hT A)
  have hk : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hd' := hd (1 / (2 * (Module.finrank ℚ K : ℝ) * (25550*10^12*T))) (by positivity)
  refine (h.and (hl.and hd')).mono ?_
  rintro a ⟨ha,⟨U,hU,hq,hheight,hbound⟩,hD⟩ hg hs
  obtain ⟨f,F,G,B,L,m,Q,hf,he,hspec,D,hx,hcov,R,hmb,hQ⟩ := ha hg hs
  have hcoef := hA a _ hspec (planeSpecialize_ne_zero D.gap D.bound D.ambient)
  rw [coefficientHeight_planeSpecialize D.gap D.bound] at hcoef
  refine ⟨f,hf,he,F,G,B,L,m,Q,U,D,hx,hcov,R,hU,hq Q hQ,
    (mul_le_mul_of_nonneg_left hcoef (by positivity)).trans hheight,?_⟩
  intro H hH hdiv _ _
  have hz : H.coeff 0 ≠ 0 := by
    obtain ⟨g, rfl⟩ := hdiv
    rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero] at hf
    exact left_ne_zero_of_mul hf
  have hdisc := hD hg hs H hH hz ((_root_.map_dvd toLaurent hdiv).trans he.symm.dvd)
  refine le_trans ?_ (hbound _ _ H D.pos (R.L_pos.trans D.gap) hmb hdisc)
  gcongr

/-- In every dimension only the rational root-discriminant bound and
the geometry in ranks at least three are required. -/
theorem theoremA_of_ramification_and_sections
    (harith : ∀ r : ℕ, 2 ≤ r → r ≤ n →
      ∀ R : Laurent ℚ r, Irreducible R → FullRank R → RationalRamification R)
    (hgeom : ∀ r : ℕ, 3 ≤ r → r ≤ n →
      ∀ F : Laurent K r, Irreducible F → FullRank F → GeometricSections F) :
    TheoremA K n := by
  apply theoremA_of_plane_sections
  intro r hr hr' F hi hf
  have hs : GeometricSections F := by
    by_cases h : r = 2
    · subst r
      exact geometricSections_plane hi hf
    · exact hgeom r (by omega) hr' F hi hf
  have hd := (lineRamification_of_rational (harith r hr hr') hi hf).discriminants hr hi.ne_zero
  exact ⟨0, hs.sections hr hd⟩

end Schinzel
