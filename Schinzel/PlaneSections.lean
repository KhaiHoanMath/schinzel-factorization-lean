module

public import Schinzel.PlaneRange
public import Schinzel.GrowingFactors
public import Schinzel.PrimitiveFactorization

@[expose] public section

/-!
# Plane sections sufficient for Theorem A

For each primitive direction one may choose a different plane equation.
It is enough to produce the discriminant lower bound for the small
irreducible factors of its nontorsion part. Factors of bounded degree
can be discarded by the degree escape theorem.
-/

namespace Schinzel
open Polynomial Real

variable {K : Type*} [Field K] [NumberField K] {r n : ℕ}

/-- Conditions on a plane equation and the discriminants of the factors
of f. The same plane must work for all these factors. -/
def PlaneSection (f : K[X]) (D : ℕ) : Prop :=
  ∃ (F G : Polynomial (K[X])) (B L m Q : ℕ) (U : ℝ),
    PlaneData F G f B L m f.natDegree ∧ ¬ Polynomial.C X ∣ F ∧
    (∀ j, 0 < j → j ≤ Q → Irreducible (bivariateLaurent (coverPoly (B%j) j F))) ∧
    PlaneRange m B L Q ∧ 1 ≤ U ∧ 25550*10^12*U ≤ log Q ∧
    (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ U ∧
    ∀ H : K[X], Irreducible H → H ∣ f → D < H.natDegree → 2 * H.natDegree ≤ f.natDegree →
      (Module.finrank ℚ K : ℝ) * (H.natDegree * log ((m:ℝ)*B) -
        discriminantHeight H + 2*H.natDegree*planeCoefficientHeight G) ≤ H.natDegree*U

theorem PlaneSection.irreducible {f : K[X]} {D : ℕ} (h : PlaneSection f D)
    (h0 : f.coeff 0 ≠ 0) (hu : ¬ IsUnit f.toLaurent)
    (hdeg : ∀ H : K[X], Irreducible H → H ∣ f → D < H.natDegree) :
    Irreducible f.toLaurent := by
  obtain ⟨F, G, B, L, m, Q, U, E, hx, hc, R, hU, hq, hh, ht⟩ := h
  by_contra hbad
  obtain ⟨H, hi, he, hsmall⟩ := small_ordinary_factor h0 hu hbad
  have hz : H.coeff 0 ≠ 0 := by
    obtain ⟨g, rfl⟩ := he
    rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero] at h0
    exact left_ne_zero_of_mul h0
  have A : PlaneData F G H B L m H.natDegree :=
    ⟨E.constant, E.factor, E.ambient, E.degree, E.pos, E.bound, E.gap, he.trans E.divisor, rfl⟩
  have hlo := A.large_degree hi.squarefree hz hi.natDegree_pos hx hc R hU (by linarith)
    hh (ht H hi he (hdeg H hi he) hsmall) (ε := 1/350) (by norm_num) (by linarith)
  have hmax := (natDegree_le_of_dvd E.divisor E.ambient_degree.2).trans E.ambient_degree.1
  have hgap := (R.scale E.pos (R.L_pos.trans E.gap)).gap
  have hb : B ≤ m*B := Nat.le_mul_of_pos_left _ E.pos
  have ht : 4*(H.natDegree:ℝ) ≤ 3*((m:ℝ)*B) := by
    exact_mod_cast (show 4*H.natDegree ≤ 3*(m*B) by omega)
  have hpos : 0 < (H.natDegree:ℝ) := Nat.cast_pos.mpr hi.natDegree_pos
  linarith only [hlo, ht, hpos]

/-- The outstanding global input. The cutoff D is uniform for one fixed
Laurent polynomial, while the section may depend on the direction. -/
def PlaneSections (K : Type*) [Field K] [NumberField K] (r : ℕ) : Prop :=
  ∀ J : Laurent K r, Irreducible J → FullRank J → ∃ D : ℕ,
    Outside (fun a => coordGcd a = 1 → StableAlong J a →
      ∃ f : K[X], f.coeff 0 ≠ 0 ∧ Associated (core (spec a J)) f.toLaurent ∧ PlaneSection f D)

theorem PlaneSections.primitive (hr : 2 ≤ r) (h : PlaneSections K r) :
    PrimitiveLines K r := by
  intro J hj hjr
  obtain ⟨D, hD⟩ := h J hj hjr
  refine (hD.and ((outside_core_nonunit hr hj hjr).and
    (outside_factor_degree hr hj hjr D))).mono ?_
  rintro a ⟨ha, hu, hd⟩ hg hs
  obtain ⟨f, hf, he, hp⟩ := ha hg hs
  refine he.symm.irreducible (hp.irreducible hf (fun h => hu (he.symm.isUnit h)) ?_)
  intro H hi hdiv
  have hz : H.coeff 0 ≠ 0 := by
    obtain ⟨g, rfl⟩ := hdiv
    rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero] at hf
    exact left_ne_zero_of_mul hf
  exact hd H hi hz ((_root_.map_dvd toLaurent hdiv).trans he.symm.dvd)

/-- Conditional reduction. Neither a Fourier nor a determinant estimate
is assumed of the plane sections. -/
theorem theoremA_of_plane_sections
    (h : ∀ r : ℕ, 2 ≤ r → r ≤ n → PlaneSections K r) : TheoremA K n :=
  theoremA_of_primitive fun r hr hn => (h r hr hn).primitive hr

end Schinzel
