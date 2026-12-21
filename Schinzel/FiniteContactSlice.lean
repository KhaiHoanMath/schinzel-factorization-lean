module

public import Schinzel.FiniteContactIncrement

@[expose] public section

/-!
# Clearing a Laurent monomial at a contact point

For arbitrary integral exponents aᵢ, choose m no larger than the least
aᵢ. The ordinary polynomial P(T) = ∑ cᵢ T^(aᵢ-m) has the same roots
away from zero. Translating P at t and restoring t^m gives precisely
the binomial moments with shifted exponents. At a point of order j this
shift leaves the first nonzero moment unchanged.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Polynomial Finset FiniteJet

variable {K ι : Type*} [Field K]

def slice (s : Finset ι) (a : ι → ℤ) (c : ι → K) (m : ℤ) : K[X] :=
  ∑ i ∈ s, C (c i) * X ^ (a i - m).toNat

/-- The individual terms at an auxiliary point (t,u). -/
def weight (a b : ι → ℤ) (c : ι → K) (t u : K) (i : ι) : K :=
  c i * t ^ a i * u ^ b i

/-- The Euler derivative of the unshifted Laurent polynomial. -/
def response (s : Finset ι) (a : ι → ℤ) (c : ι → K) (x : K) : K :=
  ∑ i ∈ s, c i * x ^ a i * (a i:K)

variable {s : Finset ι} {a b : ι → ℤ} {c : ι → K} {m : ℤ} {t : K}

theorem coeff_slice (hm : ∀ i ∈ s, m ≤ a i) (ht : t ≠ 0) (k : ℕ) :
    t ^ m * (translated (slice s a c m) t).coeff k =
      jet s (fun i => a i - m) (fun i => c i * t ^ a i) k := by
  rw [translated,slice,Polynomial.sum_comp,finsetSum_coeff,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : ((a i - m).toNat:ℤ) = a i - m := Int.toNat_of_nonneg (sub_nonneg.mpr (hm i hi))
  have ht' : t ^ m * t ^ (a i - m).toNat = t ^ a i := by
    rw [← zpow_natCast, h, ← zpow_add₀ ht, add_sub_cancel]
  dsimp only
  rw [C_mul_comp, X_pow_comp, mul_pow, ← map_pow, coeff_C_mul, coeff_C_mul,
    coeff_one_add_X_pow, ← h, Ring.choose_natCast, Int.toNat_natCast, Int.cast_natCast, ← ht']
  ring

theorem eval_slice (hm : ∀ i ∈ s, m ≤ a i) (ht : t ≠ 0) :
    t ^ m * (slice s a c m).eval t = ∑ i ∈ s, c i * t ^ a i := by
  simpa [translated,coeff_zero_eq_eval_zero,eval_comp] using
    (coeff_slice (c := c) hm ht 0)

theorem root_slice (hm : ∀ i ∈ s, m ≤ a i) (ht : t ≠ 0)
    (h : ∑ i ∈ s, c i * t ^ a i = 0) :
    (slice s a c m).eval t = 0 :=
  (mul_eq_zero.mp ((eval_slice hm ht).trans h)).resolve_left (zpow_ne_zero _ ht)

theorem translated_one (P : K[X]) (t : K) :
    (translated P t).coeff 1 = t * P.derivative.eval t := by
  have h : (translated P t).coeff 1 = (translated P t).derivative.eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  rw [h, translated, derivative_comp]
  simp [eval_comp]

theorem response_eq (hm : ∀ i ∈ s, m ≤ a i) (ht : t ≠ 0)
    (h : ∑ i ∈ s, c i * t ^ a i = 0) :
    response s a c t = t ^ m * (t * (slice s a c m).derivative.eval t) := by
  rw [← translated_one,coeff_slice hm ht,jet_one]
  simp only [Int.cast_sub, mul_sub, sum_sub_distrib, ← sum_mul,h,zero_mul,sub_zero]
  rfl

/-- Vandermonde's convolution for the shifted moments. -/
theorem jet_shift (s : Finset ι) (a : ι → ℤ) (w : ι → K) (m : ℤ) (k : ℕ) :
    jet s (fun i => a i - m) w k =
      ∑ p ∈ antidiagonal k, jet s a w p.1 * ((Ring.choose (-m) p.2:ℤ):K) := by
  simp only [jet, sum_mul]
  rw [sum_comm (s := antidiagonal k)]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_eq_add_neg, Ring.add_choose_eq k (Commute.all _ _), Int.cast_sum,mul_sum]
  simp only [Int.cast_mul,mul_assoc]

theorem jet_shift_of_vanishing {w : ι → K} {k : ℕ}
    (h : ∀ l < k, jet s a w l = 0) (m : ℤ) :
    jet s (fun i => a i - m) w k = jet s a w k := by
  rw [jet_shift, sum_eq_single_of_mem (k,0) (mem_antidiagonal.mpr (by simp))]
  · simp
  · rintro ⟨u,v⟩ huv hne
    have huv' : u + v = k := mem_antidiagonal.mp huv
    have hu : u < k := by
      by_contra! h'
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp [h u hu]

/-- Returning from S=u to S=1 in a torus slice. -/
theorem coeff_at_centre (hm : ∀ i ∈ s, m ≤ a i) (ht : t ≠ 0)
    (b : ι → ℤ) {u : K} (hu : u ≠ 0) (k : ℕ) :
    t ^ m * (translated (slice s a c m) t).coeff k =
      ∑ i ∈ s, (weight a b c t u i * ((Ring.choose (a i - m) k:ℤ):K)) * (u⁻¹)^b i := by
  rw [coeff_slice hm ht]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [weight]
  rw [inv_zpow,mul_right_comm _ _ ((u ^ b i)⁻¹), mul_assoc _ (u^b i),
    mul_inv_cancel₀ (zpow_ne_zero _ hu),mul_one]

end Schinzel.FiniteContact
