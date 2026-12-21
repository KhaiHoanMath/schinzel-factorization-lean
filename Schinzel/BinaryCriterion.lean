module

public import Schinzel.BinaryModel
public import Schinzel.BinaryHeight

@[expose] public section

/-!
# The discriminant criterion in two variables

All the geometry of a section can be carried out over the ground field in
rank two. It is enough to have the discriminant estimate at a single fixed
relative accuracy, depending only on the degree of the number field.
-/

namespace Schinzel
open Polynomial Real

variable {K : Type*} [Field K] [NumberField K] {J : Laurent K 2}

/-- A single tolerance suffices. The input concerns univariate divisors of
the original line and uses no auxiliary plane equation. -/
def BinaryDiscriminants (J : Laurent K 2) : Prop :=
  Outside (fun a => coordGcd a = 1 → StableAlong J a →
    ∀ H : K[X], Irreducible H → H.coeff 0 ≠ 0 → H.toLaurent ∣ core (spec a J) →
      (1 - planeTolerance K) * (H.natDegree * log (radius a)) ≤ discriminantHeight H)

theorem LineDiscriminants.binary (h : LineDiscriminants J) : BinaryDiscriminants J :=
  h _ planeTolerance_pos

theorem BinaryDiscriminants.sections (h : BinaryDiscriminants J)
    (hj : Irreducible J) (hr : FullRank J) :
    Outside (fun a => coordGcd a = 1 → StableAlong J a →
      ∃ f : K[X], f.coeff 0 ≠ 0 ∧ Associated (core (spec a J)) f.toLaurent ∧ PlaneSection f 0) := by
  obtain ⟨C, hc, hm⟩ := binary_model hj hr
  obtain ⟨A, _, hA⟩ := spec_coefficientHeight_bound J
  obtain ⟨_, _, hw⟩ := hr.core_width (by decide) hj
  have hl := outside_radius (by decide : 2 ≤ 2) (binary_loss (K := K) hc A)
  have hn : Outside (fun a => spec a J ≠ 0) := ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  unfold BinaryDiscriminants at h
  refine ((hm.and h).and (hl.and (hn.and hw))).mono ?_
  rintro a ⟨⟨ha, hD⟩, ⟨U, hU, hq, hheight, hbound⟩, hne, f, hf, he, _⟩ hg hs
  obtain ⟨F, B, L, Q, h0, hx, hp, hi, hmB, hQ, R, hst, hspec⟩ := ha hg hs
  have hb : 0 < B := by
    have := R.gap
    exact lt_of_lt_of_le (Nat.mul_pos R.L_pos (pow_pos (by have := R.Q_min; omega) _)) this
  have hgap : L < B := lt_of_lt_of_le (show L < 2*L by have := R.L_pos; omega)
    (R.scale hp hb).gap
  have hF : F ≠ 0 := fun e => h0 (by rw [e, coeff_zero])
  have hcoef := hA a _ hspec (planeSpecialize_ne_zero hgap hi hF)
  rw [coefficientHeight_planeSpecialize hgap hi] at hcoef
  have hdiv : f ∣ planeSpecialize B F :=
    (RankOne.toLaurent_dvd_iff hf).mp (he.symm.dvd.trans ((isCore_core hne).dvd.trans hspec.dvd))
  refine ⟨f, hf, he, F, F, B, L, F.natDegree, Q, U,
    ⟨h0, dvd_rfl, hF, rfl, hp, hi, hgap, hdiv, rfl⟩, hx,
    fun j hj _ => hst.cyclic_cover_laurent hj (Nat.div_add_mod B j).symm, R, hU, hq Q hQ,
    (mul_le_mul_of_nonneg_left hcoef (by positivity)).trans hheight, ?_⟩
  intro H hH hd _ _
  have hz : H.coeff 0 ≠ 0 := by
    obtain ⟨g, rfl⟩ := hd
    rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero] at hf
    exact left_ne_zero_of_mul hf
  have hd' := hD hg hs H hH hz ((_root_.map_dvd toLaurent hd).trans he.symm.dvd)
  refine le_trans ?_ (hbound _ _ H hp hb hmB hd')
  gcongr

/-- A reduction of the full plane theorem to the arithmetic lower bound.
There is no restriction on the number field or the support of the input. -/
theorem theoremA_plane_of_discriminants
    (h : ∀ J : Laurent K 2, Irreducible J → FullRank J → BinaryDiscriminants J) :
    TheoremA K 2 := by
  apply theoremA_of_plane_sections
  intro r h₂ hr
  have : r = 2 := by omega
  subst r
  intro J hj hr
  exact ⟨0, (h J hj hr).sections hj hr⟩

end Schinzel
