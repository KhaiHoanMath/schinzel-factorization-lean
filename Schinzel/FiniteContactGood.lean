module

public import Schinzel.FiniteContactSlice

@[expose] public section

/-!
# A simple contact on an auxiliary torus

At (t,u) on the curve, A is the logarithmic derivative in u,
and the kth moment in t is the coefficient of Z^k after t ↦ t(1+Z).
The arguments below pass from the moments at (t,u) to the Newton
edge at (t,1) and thence to the Euler derivative at a nearby root.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Polynomial Finset FiniteJet

variable {K ι : Type*} [Field K] {s : Finset ι} {a b : ι → ℤ} {c : ι → K}
  {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {m : ℤ} {t u x : K} {B : ℝ}

def transverse (s : Finset ι) (a b : ι → ℤ) (c : ι → K) (t u : K) :=
  ∑ i ∈ s, weight a b c t u i * (b i:K)

private theorem ne_of_unit (h : v t = 1) : t ≠ 0 :=
  fun e => zero_ne_one (by simpa only [e,map_zero] using h)

include hv

/-- Exact identity (mv:eval) after restoring the monomial t^m. The
normalization B is an upper bound on all monomial norms. -/
theorem centre_value (hm : ∀ i ∈ s, m ≤ a i) (ht : t ≠ 0)
    (hu : v (u-1) < 1) (hB : 0 ≤ B) (hw : ∀ i ∈ s, v (weight a b c t u i) ≤ B)
    (h0 : ∑ i ∈ s, weight a b c t u i = 0) (hsmall : B * v (u-1) < v (transverse s a b c t u)) :
    v (t ^ m * (slice s a c m).eval t) = v (transverse s a b c t u) * v (u-1) := by
  have hu' := unit_of_near hv hu
  have hdist := inv_distance hu'
  have h' := first_order hv s _ b hB hw h0 (u := u⁻¹)
    (by rw [map_inv₀,hu',inv_one]) (by rwa [hdist])
  rw [hdist] at h'
  rw [eval_slice hm ht]
  refine Eq.trans (congrArg v (sum_congr rfl ?_)) h'
  intro i _
  rw [weight,inv_zpow,mul_assoc,mul_inv_cancel₀ (zpow_ne_zero _ (ne_of_unit hu')),mul_one]

/-- Uniform control of every coefficient under the same displacement. -/
theorem centre_error (hm : ∀ i ∈ s, m ≤ a i) (ht : t ≠ 0)
    (hu : v (u-1) < 1) (hB : 0 ≤ B) (hw : ∀ i ∈ s, v (weight a b c t u i) ≤ B) (k : ℕ) :
    v (t ^ m * (translated (slice s a c m) t).coeff k -
      jet s (fun i => a i - m) (weight a b c t u) k) ≤ B * v (u-1) := by
  have hu' := unit_of_near hv hu
  rw [coeff_at_centre hm ht b (ne_of_unit hu'),← inv_distance hu']
  apply variation hv s _ b hB _ (by rwa [inv_distance hu'])
  intro i hi
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) (integral_int hv _)).trans (hw i hi)

/-- All the data for a good contact are expressed at the critical
point and the root. The unit hypotheses need only be imposed on
the two derivatives. The original coefficients may be nonunits. -/
structure Good (v : AbsoluteValue K ℝ) (s : Finset ι) (a b : ι → ℤ) (c : ι → K)
    (x t u : K) (p j : ℕ) : Prop where
  prime : p.Prime
  positive : 0 < j
  tame : j < p
  over : v (p:K) < 1
  centre : v t = 1
  close : v (x/t - 1) < 1
  simple : v (u-1) = v (p:K)
  integral : ∀ i ∈ s, v (c i) ≤ 1
  contact : ∀ k < j, jet s a (weight a b c t u) k = 0
  leading : v (jet s a (weight a b c t u) j) = 1
  smooth : v (transverse s a b c t u) = 1

/-- Simple-contact equation at the original Laurent root. -/
theorem sparse_equation [CharZero K] {p j : ℕ} (good : Good v s a b c x t u p j)
    (hroot : ∑ i ∈ s, c i * x ^ a i = 0) :
    v (response s a c x)^j = v (p:K)^(j-1) := by
  have hs : s.Nonempty := by
    by_contra! he
    have h := good.leading
    simp [jet,he] at h
  obtain ⟨l,_,hm⟩ := exists_min_image s a hs
  let m := a l
  let P := slice s a c m
  have ht := ne_of_unit good.centre
  have hu := good.simple.trans_lt good.over
  have hx : v x = 1 := by
    have he := unit_of_near hv good.close
    rwa [map_div₀,good.centre,div_one] at he
  have hw (i : ι) (hi : i ∈ s) : v (weight a b c t u i) ≤ 1 := by
    rw [weight,map_mul,map_mul,map_zpow₀,map_zpow₀,good.centre,unit_of_near hv hu,
      one_zpow,one_zpow,mul_one,mul_one]
    exact good.integral i hi
  have h0 := good.contact 0 good.positive
  rw [jet_zero] at h0
  have hc : v (P.eval t) = v (p:K) := by
    have he := centre_value hv hm ht hu zero_le_one hw h0 (by rw [one_mul,good.smooth]; exact hu)
    rw [map_mul,map_zpow₀,good.centre,one_zpow,one_mul,good.smooth,one_mul,good.simple] at he
    exact he
  have hcoeff (k : ℕ) (hk : k ≤ j) :
      v (t^m * (translated P t).coeff k - jet s a (weight a b c t u) k) ≤ v (p:K) := by
    have he := centre_error hv hm ht hu zero_le_one hw k
    rw [jet_shift_of_vanishing (fun w h => good.contact w (h.trans_le hk)),one_mul,
      good.simple] at he
    exact he
  have hlead : v ((translated P t).coeff j) = 1 := by
    have he := norm_eq_of_close hv ((hcoeff j le_rfl).trans_lt
      (good.over.trans_eq good.leading.symm))
    rwa [map_mul,map_zpow₀,good.centre,one_zpow,one_mul,good.leading] at he
  have hlo (k : ℕ) (hk : k < j) : v ((translated P t).coeff k) ≤ v (P.eval t) := by
    rw [hc]
    have he := hcoeff k hk.le
    rwa [good.contact k hk,sub_zero,map_mul,map_zpow₀,good.centre,one_zpow,one_mul] at he
  have hhi (k : ℕ) (_ : j < k) : v ((translated P t).coeff k) ≤ 1 := by
    have he := coeff_slice (c := c) hm ht k
    have hh : v (t^m * (translated P t).coeff k) ≤ 1 := by
      rw [show t^m * (translated P t).coeff k = _ from he]
      apply bound_sum hv zero_le_one
      intro i hi
      rw [map_mul,map_mul,map_zpow₀,good.centre,one_zpow,mul_one]
      exact (mul_le_of_le_one_right (v.nonneg _) (integral_int hv _)).trans (good.integral i hi)
    rwa [map_mul,map_zpow₀,good.centre,one_zpow,one_mul] at hh
  have hne : P.eval t ≠ 0 := by
    intro he
    rw [he,map_zero] at hc
    exact (v.pos (Nat.cast_ne_zero.mpr good.prime.ne_zero)).ne hc
  have hd := translated_derivative hv good.centre (root_slice hm (ne_of_unit hx) hroot)
    good.close hne hlead hlo hhi good.positive
    (unit_of_lt_prime hv good.prime good.over good.positive good.tame)
  rw [response_eq hm (ne_of_unit hx) hroot,map_mul,map_mul,map_zpow₀,hx,one_zpow,one_mul,one_mul]
  exact hd.trans (congrArg (· ^ (j-1)) hc)

end Schinzel.FiniteContact
