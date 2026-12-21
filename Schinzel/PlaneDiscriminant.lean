module

public import Schinzel.IndexedBudget
public import Schinzel.FibrePatchEntry

@[expose] public section

/-!
# A finite degree estimate for a divisor of a plane specialization

The discriminant and the coefficient height are the arithmetic inputs.
The error conditions are scalar inequalities. No assumption on a choice
of embedding, analytic branches, Laurent polynomials, grids or minors
occurs in the degree estimate.
-/

namespace Schinzel
open Polynomial NumberField Real Grid

variable {K : Type*} [Field K] [NumberField K] {F G : Polynomial (K[X])}
    {H f : K[X]} {B L n d Q P : ℕ} {M C₀ A τ ε : ℝ}

theorem IndexedDivisor.sheets [NeZero B]
    {v : InfinitePlace K} (D : IndexedDivisor F G H B L n d M C₀ v)
    (D₀ : PlaneData F G H B L n d) (hd : d ≤ n*B)
    (hc : ∀ j, 0 < j → j ≤ Q → Irreducible (bivariateLaurent (coverPoly (B%j) j F)))
    (hC : 0 ≤ C₀) (hh : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ C₀)
    (S : PlaneScale n B L Q P M A τ) (T : PlaneBudget G H n B L d Q P M C₀ τ)
    (hm : ∀ q, 0 < q → q ≤ Q → D.LargeMinor (n*B) q) :
    SheetBounds D.row Q d T.E T.Δ := by
  refine D.sheets_of_approximants D₀ hd hc hC hh S T hm ?_
  intro q inst hq
  exact D.approximants D₀ S.L_pos S.M_min S.mesh S.A_min S.growth S.margin S.size
    ((Nat.cast_le.mpr hq).trans S.order)

/-- Finite form of the degree comparison in §4. Only the covers of orders
at most Q are needed. The upper bound is the elementary support estimate. -/
theorem PlaneData.degree_of_discriminant (D₀ : PlaneData F G H B L n d)
    (hs : Squarefree H) (h0 : H.coeff 0 ≠ 0) (hd : 0 < d)
    (hx : ¬ Polynomial.C X ∣ F)
    (hc : ∀ j, 0 < j → j ≤ Q → Irreducible (bivariateLaurent (coverPoly (B%j) j F)))
    (hC : 0 ≤ C₀) (hh : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ C₀)
    (S : PlaneScale n B L Q P M A τ) (T : PlaneBudget G H n B L d Q P M C₀ τ)
    (hε : 0 ≤ ε) (he : 73*T.Δ ≤ ε * (d * log Q)) :
    (1 - 70 * ε) * ((n:ℝ)*B) ≤ d ∧ d ≤ n*B + L := by
  let _ : NeZero n := ⟨D₀.pos.ne'⟩
  let _ : NeZero B := ⟨(S.L_pos.trans D₀.gap).ne'⟩
  have hu := (natDegree_le_of_dvd D₀.divisor D₀.ambient_degree.2).trans D₀.ambient_degree.1
  rw [D₀.size] at hu
  refine ⟨?_, hu⟩
  by_cases hd' : d ≤ n*B
  · by_cases hε' : ε ≤ 1/70
    · obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
      have hQ := S.Q_pos
      obtain ⟨D, hm⟩ := D₀.indexed_family hs h0 hd hd' v hx S.L_pos S.M_min S.mesh
        hC hh hQ hc
      have ht := D.sheets D₀ hd' hc hC hh S T hm
      have hpow : Q^3 ≤ Q^42 := Nat.pow_le_pow_right hQ (by decide)
      have hB := S.B_min
      have hb : 2*(3*Q^40)*Q^2 ≤ B := by convert hB using 1; ring
      have hs' := (sheetBound_le hQ T.phase T.correction).trans he
      have h := (ht.covers (by omega) (by positivity) hb).degree hQ (by omega) S.Q_min
        (by exact_mod_cast hd) hε hε'
        (ht.small_error _ hQ (by positivity) (by rwa [mul_assoc])) hs'
      linarith only [(abs_le.mp h).1]
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
        (Nat.cast_nonneg d)
  · refine le_trans (mul_le_of_le_one_left (by positivity) (by linarith)) ?_
    exact_mod_cast (le_of_not_ge hd')

/-- For irreducibility it suffices to work at one fixed precision.
The polynomial f may be a proper divisor of the specialization. -/
theorem PlaneData.irreducible_of_discriminant (D₀ : PlaneData F G f B L n d)
    (h0 : f.coeff 0 ≠ 0) (hd : 0 < d) (hx : ¬ Polynomial.C X ∣ F)
    (hc : ∀ j, 0 < j → j ≤ Q → Irreducible (bivariateLaurent (coverPoly (B%j) j F)))
    (hC : 0 ≤ C₀) (hh : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ C₀)
    (S : PlaneScale n B L Q P M A τ)
    (ht : ∀ H : K[X], Irreducible H → H ∣ f → 2 * H.natDegree ≤ d →
      ∃ T : PlaneBudget G H n B L H.natDegree Q P M C₀ τ,
        25550*T.Δ ≤ H.natDegree * log Q) :
    Irreducible f.toLaurent := by
  have hp : ¬ IsUnit f.toLaurent := by
    intro hu
    have hn := not_isUnit_of_natDegree_pos f (D₀.size.symm ▸ hd)
    exact hn (isUnit_iff_dvd_one.mpr ((RankOne.toLaurent_dvd_iff h0).mp hu.dvd))
  by_contra hbad
  obtain ⟨H, hi, he, hsmall⟩ := small_ordinary_factor h0 hp hbad
  rw [D₀.size] at hsmall
  have hz : H.coeff 0 ≠ 0 := by
    obtain ⟨g, rfl⟩ := he
    rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero] at h0
    exact left_ne_zero_of_mul h0
  have D : PlaneData F G H B L n H.natDegree :=
    ⟨D₀.constant, D₀.factor, D₀.ambient, D₀.degree, D₀.pos, D₀.bound, D₀.gap,
      he.trans D₀.divisor, rfl⟩
  obtain ⟨T, ht⟩ := ht H hi he hsmall
  have hlo := (D.degree_of_discriminant hi.squarefree hz hi.natDegree_pos hx hc hC hh
    S T (ε := 1/350) (by norm_num) (by linarith only [ht])).1
  have hu := (natDegree_le_of_dvd D₀.divisor D₀.ambient_degree.2).trans D₀.ambient_degree.1
  rw [D₀.size] at hu
  have hB : B ≤ n*B := Nat.le_mul_of_pos_left _ D₀.pos
  have he : 4*H.natDegree ≤ 3*(n*B) := by have := S.gap; omega
  have h' : 4*(H.natDegree:ℝ) ≤ 3*((n:ℝ)*B) := by exact_mod_cast he
  have hpos : 0 < (H.natDegree:ℝ) := Nat.cast_pos.mpr hi.natDegree_pos
  linarith only [hlo, h', hpos]

end Schinzel
