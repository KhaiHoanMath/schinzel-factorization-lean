module

public import Schinzel.FiniteContact

@[expose] public section

/-!
# Changes of the second torus coordinate

All estimates are polynomial identities or finite sums. In particular
negative exponents do not require an analytic convergence argument.
-/

namespace Schinzel.FiniteContact

open Finset

variable {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {u : K}
include hv

theorem bound_sum {s : Finset ι} {f : ι → K} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  rcases s.eq_empty_or_nonempty with h'|h'
  · rwa [h',sum_empty,map_zero]
  obtain ⟨i,hi,hle⟩ := hv.finset_image_add_of_nonempty f h'
  exact hle.trans (h i hi)

theorem norm_eq_of_close {x y : K} (h : v (x-y) < v y) : v x = v y := by
  have h' := hv.add_eq_right_of_lt v.map_neg h
  rwa [sub_add_cancel] at h'

theorem unit_of_near (h : v (u-1) < 1) : v u = 1 :=
  (norm_eq_of_close hv (y := 1) (by rwa [map_one])).trans (map_one v)

omit hv in
theorem inv_distance (hu : v u = 1) : v (u⁻¹ - 1) = v (u - 1) := by
  have hn : u ≠ 0 := fun e => zero_ne_one (by simpa only [e,map_zero] using hu)
  rw [← mul_one (v (u⁻¹ - 1)), ← hu, ← map_mul, sub_mul, inv_mul_cancel₀ hn, one_mul,
    ← neg_sub u 1,v.map_neg]

/-- Every integral power of a unit has an integral second-order
Taylor remainder. -/
theorem power_remainder (hu : v u = 1) (m : ℤ) :
    v (u ^ m - 1 - (m:K) * (u-1)) ≤ v (u-1)^2 := by
  have hn : u ≠ 0 := fun e => zero_ne_one (by simpa only [e,map_zero] using hu)
  let E (n : ℤ) := u ^ n - 1 - (n:K) * (u-1)
  have he (n : ℤ) : E (n+1) = E n * u + (n:K) * (u-1)^2 := by
    unfold E
    rw [zpow_add₀ hn, zpow_one, Int.cast_add, Int.cast_one]
    ring
  have hsq (n : ℤ) : v ((n:K) * (u-1)^2) ≤ v (u-1)^2 := by
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (FiniteJet.integral_int hv _)
  change v (E m) ≤ _
  induction m using Int.induction_on with
  | zero => simp [E]
  | succ i ih =>
    rw [he]
    refine (hv _ _).trans (max_le ?_ (hsq _))
    rwa [map_mul, hu, mul_one]
  | pred i ih =>
    let n := -(i:ℤ) - 1
    have he' : E n * u = E (-(i:ℤ)) + - ((n:K)*(u-1)^2) := by
      rw [show -(i:ℤ) = n+1 from (sub_add_cancel _ _).symm, he, add_neg_cancel_right]
    change v (E n) ≤ _
    rw [← mul_one (v (E n)), ← hu, ← map_mul, he']
    refine (hv _ _).trans (max_le ih ?_)
    rw [v.map_neg]
    exact hsq _

theorem power_distance (hu : v (u-1) < 1) (m : ℤ) :
    v (u ^ m - 1) ≤ v (u-1) := by
  have h := hv (u^m-1-(m:K)*(u-1)) ((m:K)*(u-1))
  rw [sub_add_cancel] at h
  refine h.trans (max_le ((power_remainder hv (unit_of_near hv hu) m).trans ?_) ?_)
  · rw [sq]
    exact mul_le_of_le_one_left (v.nonneg _) hu.le
  · rw [map_mul]
    exact mul_le_of_le_one_left (v.nonneg _) (FiniteJet.integral_int hv _)

/-- Variation of a weighted Laurent sum by a small multiplicative step. -/
theorem variation (s : Finset ι) (w : ι → K) (b : ι → ℤ) {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ i ∈ s, v (w i) ≤ B) (hu : v (u-1) < 1) :
    v ((∑ i ∈ s, w i * u ^ b i) - ∑ i ∈ s, w i) ≤ B * v (u-1) := by
  rw [← sum_sub_distrib]
  apply bound_sum hv (mul_nonneg hB (v.nonneg _))
  intro i hi
  rw [← mul_sub_one, map_mul]
  exact mul_le_mul (hw i hi) (power_distance hv hu _) (v.nonneg _) hB

/-- If the curve equation holds at the starting point, then the
linear term determines the exact value at the second point. -/
theorem first_order (s : Finset ι) (w : ι → K) (b : ι → ℤ) {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ i ∈ s, v (w i) ≤ B) (h0 : ∑ i ∈ s, w i = 0)
    (hu : v u = 1) (hsmall : B * v (u-1) < v (∑ i ∈ s, w i * (b i:K))) :
    v (∑ i ∈ s, w i * u ^ b i) = v (∑ i ∈ s, w i * (b i:K)) * v (u-1) := by
  by_cases he : u = 1
  · simp [he,h0]
  have hd : 0 < v (u-1) := v.pos (sub_ne_zero.mpr he)
  rw [← map_mul]
  apply norm_eq_of_close hv
  rw [map_mul, ← sub_zero (∑ i ∈ s, w i * u ^ b i), ← h0,
    sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hsmall hd)
  rw [mul_assoc, ← sq]
  apply bound_sum hv (mul_nonneg hB (sq_nonneg _))
  intro i hi
  rw [← mul_sub_one, mul_assoc, ← mul_sub, map_mul]
  exact mul_le_mul (hw i hi) (power_remainder hv hu _) (v.nonneg _) hB

/-- Residue characteristic larger than j makes j a unit. -/
theorem unit_of_lt_prime {p j : ℕ} (hp : p.Prime) (h : v (p:K) < 1)
    (hj : 0 < j) (hjp : j < p) : v (j:K) = 1 := by
  have hcop := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ j from
    fun hd => (Nat.le_of_dvd hj hd).not_gt hjp)
  have he := Nat.gcd_eq_gcd_ab p j
  rw [hcop.gcd_eq_one, Nat.cast_one] at he
  have he' := congrArg (fun n : ℤ => (n:K)) he
  simp only [Int.cast_one,Int.cast_add,Int.cast_mul,Int.cast_natCast] at he'
  apply le_antisymm (FiniteJet.integral_nat hv j)
  by_contra! h'
  have hv' := hv ((p:K) * (p.gcdA j : K)) ((j:K) * (p.gcdB j:K))
  rw [← he',map_one,map_mul,map_mul] at hv'
  apply hv'.not_gt
  exact max_lt ((mul_le_of_le_one_right (v.nonneg _) (FiniteJet.integral_int hv _)).trans_lt h)
    ((mul_le_of_le_one_right (v.nonneg _) (FiniteJet.integral_int hv _)).trans_lt h')

end Schinzel.FiniteContact
