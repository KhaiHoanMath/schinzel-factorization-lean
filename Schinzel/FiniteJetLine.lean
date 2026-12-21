module

public import Schinzel.FiniteJetGcd
public import Schinzel.ProjectedGcd
public import Schinzel.RootGap
public import Mathlib.RingTheory.PowerSeries.Binomial

@[expose] public section

/-!
# Taylor expansion on the one-parameter subgroup

Here the coefficient is taken in the actual Laurent evaluation at x(1+X).
In particular no polynomial shift of the exponents and no injectivity
of their projections are needed.
-/

noncomputable section
namespace Schinzel.FiniteJet

open PowerSeries

variable {K L : Type*} [Field K] [Field L] {n : ℕ}

/-- The coordinate on the formal neighbourhood of 1 in the torus. -/
def oneAddX (L : Type*) [Field L] : (PowerSeries L)ˣ where
  val := 1 + X
  inv := binomialSeries L (-1 : ℤ)
  val_inv := by
    have h : binomialSeries L (1:ℤ) = 1 + X := by
      simpa using (binomialSeries_nat (R := ℤ) (A := L) 1)
    rw [← h, ← binomialSeries_add, add_neg_cancel, binomialSeries_zero]
  inv_val := by
    have h : binomialSeries L (1:ℤ) = 1 + X := by
      simpa using (binomialSeries_nat (R := ℤ) (A := L) 1)
    rw [← h, ← binomialSeries_add, neg_add_cancel, binomialSeries_zero]

theorem oneAddX_zpow (m : ℤ) :
    ((oneAddX L ^ m : (PowerSeries L)ˣ) : PowerSeries L) = binomialSeries L m := by
  obtain ⟨k,rfl|rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, binomialSeries_nat]
    rfl
  · rw [zpow_neg, zpow_natCast]
    apply (oneAddX L ^ k).isUnit.mul_right_inj.mp
    rw [Units.mul_inv, Units.val_pow_eq_pow_val, show (oneAddX L : PowerSeries L) = 1 + X from rfl,
      ← binomialSeries_nat (R := ℤ), ← binomialSeries_add, add_neg_cancel, binomialSeries_zero]

/-- The Laurent series F((x(1+X))^a), viewed as a power series in X. -/
def expansion (φ : K →+* L) (x : Lˣ) (a : Vec n) (F : Laurent K n) : PowerSeries L :=
  LaurentPolynomial.eval₂ (PowerSeries.C.comp φ)
    (Units.map PowerSeries.C.toMonoidHom x * oneAddX L) (spec a F)

def term (φ : K →+* L) (x : Lˣ) (a : Vec n) (F : Laurent K n) (w : Vec n) : L :=
  φ (F.coeff w) * (x:L)^line a w

theorem coeff_expansion (φ : K →+* L) (x : Lˣ) (a : Vec n) (F : Laurent K n) (k : ℕ) :
    coeff k (expansion φ x a F) = jet F.coeff.support (line a) (term φ x a F) k := by
  unfold expansion jet
  conv => lhs; rw [← AddMonoidAlgebra.sum_coeff_single F, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [spec_single, LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.eval₂_C_mul_T,
    mul_zpow, ← map_zpow, Units.val_mul, oneAddX_zpow]
  change coeff k (PowerSeries.C (φ (F.coeff w)) *
    (PowerSeries.C ((x ^ line a w : Lˣ):L) * binomialSeries L (line a w))) = _
  rw [Units.val_zpow_eq_zpow_val, coeff_C_mul, coeff_C_mul, binomialSeries_coeff,
    zsmul_eq_mul, mul_one, ← mul_assoc]
  rfl

/-- Estimate (mv:jet), with explicit loss (t-1)v(q). -/
theorem primitive_jet [CharZero L] {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {φ : K →+* L} {x : Lˣ} {a : Vec n} {F : Laurent K n}
    (hr : FullRank F) (ha : coordGcd a = 1)
    (hx : LaurentPolynomial.eval₂ φ x (spec a F) = 0)
    (hproper : ∀ I : Finset (Vec n), I.Nonempty → I ⊂ F.coeff.support →
      ∑ w ∈ I, term φ x a F w ≠ 0)
    {E : ℝ} (hsub : ∀ I : Finset (Vec n), I.Nonempty → I ⊂ F.coeff.support →
      -Real.log (v (∑ w ∈ I, term φ x a F w)) ≤ E) :
    ∃ k : ℕ, 0 < k ∧ k < F.coeff.support.card ∧ coeff k (expansion φ x a F) ≠ 0 ∧
      -Real.log (v (coeff k (expansion φ x a F))) ≤
        E + ((F.coeff.support.card - 1:ℕ):ℝ) *
          (-Real.log (v (projectedGcd F.coeff.support a:L))) := by
  rw [eval₂_spec_sum] at hx
  simp only [coeff_expansion]
  exact log_jet (a := line a) hv rfl (hr.projectedGcd_bound ha).1 hx hproper hsub

end Schinzel.FiniteJet
