module

public import Schinzel.DiscriminantHeight

@[expose] public section

/-!
# The norm of the discriminant

The finite places are normalized by ideal norms. Their logarithmic
sum on a nonzero scalar is the negative logarithm of the absolute
field norm. For a polynomial discriminant the Gauss factors give
the correction for the content of the polynomial.
-/

namespace Schinzel
open NumberField Polynomial Real Function

variable {K : Type*} [Field K] [NumberField K]

theorem finite_log_norm {x : K} (hx : x ≠ 0) :
    (∑ᶠ v : FinitePlace K, log (v x)) = -log |(Algebra.norm ℚ x : ℝ)| := by
  have hp (v : FinitePlace K) : 0 < v x := v.val.pos hx
  rw [← log_finprod hp, FinitePlace.prod_eq_inv_abs_norm hx]
  simp only [Rat.cast_inv, Rat.cast_abs, log_inv]

theorem discriminantHeight_norm {H : K[X]} (h : H ≠ 0) (hd : H.discr ≠ 0) :
    (Module.finrank ℚ K : ℝ) * discriminantHeight H =
      log |(Algebra.norm ℚ H.discr : ℝ)| +
        (2 * (H.natDegree - 1) : ℕ) * (∑ᶠ v : FinitePlace K, log (gauss v H)) := by
  let k := 2 * (H.natDegree - 1)
  have hs : HasFiniteSupport (fun v : FinitePlace K => log (v H.discr)) :=
    (FinitePlace.hasFiniteMulSupport hd).subset fun v hv he =>
      hv (by simp [show v H.discr = 1 from he])
  have hg : HasFiniteSupport (fun v : FinitePlace K => (k : ℝ) * log (gauss v H)) :=
    (gauss_log_support h).subset fun v hv he =>
      hv (by simp [show log (gauss v H) = 0 from he])
  have he (v : FinitePlace K) :
      log (v H.discr / gauss v H ^ k) = log (v H.discr) - k * log (gauss v H) := by
    have hn : v H.discr ≠ 0 := (v.val.pos hd).ne'
    rw [log_div hn (pow_ne_zero _ (gauss_pos v h).ne'), log_pow]
  have hr : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [discriminantHeight, mul_div_cancel₀ _ hr.ne']
  change -(∑ᶠ v : FinitePlace K, log (v H.discr / gauss v H ^ k)) = _
  simp_rw [he]
  rw [finsum_sub_distrib hs hg, ← mul_finsum, finite_log_norm hd, neg_sub, sub_neg_eq_add,
    add_comm]

end Schinzel
