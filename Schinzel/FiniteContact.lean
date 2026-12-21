module

public import Schinzel.FiniteJet

@[expose] public section

/-!
# Simple contact at a finite place

In the translated polynomial the two outer terms of the first Newton
edge dominate all intermediate terms. At a root in the open disc the
two outer terms have equal absolute value. The leading derivative term
then dominates strictly, provided the contact order is a unit. This
computes the derivative needed in the discriminant bound without
passing to the splitting field of a Hensel factor.
-/

namespace Schinzel.FiniteContact

open Polynomial

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {P : K[X]} {z : K} {j : ℕ}
include hv

/-- A uniquely dominant term determines the value. The range can be
extended past the degree without a separate argument about the support. -/
theorem dominant (h : ∀ i : ℕ, i ≠ j →
    v (P.coeff i) * v z ^ i < v (P.coeff j) * v z ^ j) :
    v (P.eval z) = v (P.coeff j) * v z ^ j := by
  let m := P.natDegree + j + 1
  rw [eval_eq_sum_range' (n := m) (by unfold m; omega)]
  rw [hv.apply_sum_eq_of_lt _ v.map_neg (Finset.mem_range.mpr
    (show j < m by unfold m; omega)) ?_, map_mul, map_pow]
  intro i _ hij
  simpa only [map_mul, map_pow] using h i hij

/-- The equality of valuations in (mv:eval), for an integral expansion
with zero constant term evaluated sufficiently close to the origin. -/
theorem linear_dominates (hzero : P.coeff 0 = 0)
    (hint : ∀ i, v (P.coeff i) ≤ 1) (hz : v z < v (P.coeff 1)) :
    v (P.eval z) = v (P.coeff 1) * v z := by
  by_cases h : z = 0
  · simp [h, hzero, ← coeff_zero_eq_eval_zero]
  have hpos := v.pos h
  rw [dominant hv (j := 1), pow_one]
  intro i hi
  rw [pow_one]
  rcases eq_or_ne i 0 with rfl|hi'
  · rw [hzero, map_zero, zero_mul]
    exact mul_pos (hpos.trans hz) hpos
  · have hl : 2 ≤ i := by omega
    refine (mul_le_of_le_one_left (pow_nonneg hpos.le i) (hint i)).trans_lt ?_
    refine (pow_le_pow_of_le_one hpos.le (hz.le.trans (hint 1)) hl).trans_lt ?_
    rw [sq]
    exact mul_lt_mul_of_pos_right hz hpos

/-- The first Newton edge. A root z reducing to zero satisfies
|z|^j = |P(0)| whenever all coefficients below the first unit are
multiples of the constant coefficient in the valuation ring. -/
theorem edge (hz : v z < 1) (hroot : P.eval z = 0)
    (h0 : P.coeff 0 ≠ 0) (hj : v (P.coeff j) = 1)
    (hlo : ∀ i < j, v (P.coeff i) ≤ v (P.coeff 0))
    (hhi : ∀ i, j < i → v (P.coeff i) ≤ 1) (hjpos : 0 < j) :
    v z ^ j = v (P.coeff 0) := by
  have hz' : 0 < v z := v.pos (fun e => h0 (by rw [coeff_zero_eq_eval_zero]; exact e ▸ hroot))
  have hpos := v.pos h0
  have hhigh (i : ℕ) (hi : j < i) : v (P.coeff i) * v z ^ i < v z ^ j :=
    (mul_le_of_le_one_left (pow_nonneg hz'.le _) (hhi i hi)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ hz' hz hi)
  rcases lt_trichotomy (v z ^ j) (v (P.coeff 0)) with h|h|h
  · exfalso
    have hu : v (P.eval z) = v (P.coeff 0) * v z ^ 0 := by
      apply dominant hv
      intro i hi
      rw [pow_zero, mul_one]
      rcases lt_trichotomy i j with hl|rfl|hl
      · exact (mul_le_mul_of_nonneg_right (hlo i hl) (pow_nonneg hz'.le i)).trans_lt
          (mul_lt_of_lt_one_right hpos (pow_lt_one₀ hz'.le hz hi))
      · rwa [hj, one_mul]
      · exact (hhigh i hl).trans h
    rw [hroot, map_zero, pow_zero, mul_one] at hu
    exact hpos.ne hu
  · exact h
  · exfalso
    have hu : v (P.eval z) = v (P.coeff j) * v z ^ j := by
      apply dominant hv
      intro i hi
      rw [hj, one_mul]
      rcases lt_or_gt_of_ne hi with hl|hl
      · exact ((mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ hz'.le hz.le)).trans
          (hlo i hl)).trans_lt h
      · exact hhigh i hl
    rw [hroot, map_zero, hj, one_mul] at hu
    exact (pow_pos hz' _).ne hu

/-- For tame contact the derivative has valuation (j-1)/j times
the valuation of the constant coefficient. -/
theorem derivative_edge (hz : v z < 1) (hroot : P.eval z = 0)
    (h0 : P.coeff 0 ≠ 0) (hj : v (P.coeff j) = 1)
    (hlo : ∀ i < j, v (P.coeff i) ≤ v (P.coeff 0))
    (hhi : ∀ i, j < i → v (P.coeff i) ≤ 1)
    (hjpos : 0 < j) (htame : v (j:K) = 1) :
    v (P.derivative.eval z) = v z ^ (j-1) ∧
      v (P.derivative.eval z)^j = v (P.coeff 0)^(j-1) := by
  have he := edge hv hz hroot h0 hj hlo hhi hjpos
  have hz' : 0 < v z := v.pos (fun e => h0 (by rw [coeff_zero_eq_eval_zero]; exact e ▸ hroot))
  have hu : v (P.derivative.coeff (j-1)) = 1 := by
    rw [coeff_derivative, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hjpos, map_mul, hj, htame, one_mul]
  have hd : v (P.derivative.eval z) = v z ^ (j-1) := by
    rw [dominant hv (j := j-1), hu, one_mul]
    intro i hi
    rw [hu, one_mul, coeff_derivative, ← Nat.cast_succ, map_mul]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (v.nonneg _) (FiniteJet.integral_nat hv _))
      (pow_nonneg hz'.le _)).trans_lt ?_
    rcases lt_or_gt_of_ne hi with hl|hl
    · refine ((mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ hz'.le hz.le)).trans
        (hlo (i+1) (by omega))).trans_lt ?_
      rw [← he]
      exact pow_lt_pow_right_of_lt_one₀ hz' hz (by omega)
    · exact (mul_le_of_le_one_left (pow_nonneg hz'.le _) (hhi _ (by omega))).trans_lt
        (pow_lt_pow_right_of_lt_one₀ hz' hz hl)
  exact ⟨hd, by rw [hd, ← pow_mul, mul_comm, pow_mul, he]⟩

/-- The polynomial T ↦ P(t(1+T)) used at a critical point. -/
noncomputable def translated (P : K[X]) (t : K) := P.comp (C t * (1 + X))

/-- Translate the derivative estimate back to the original root.
The centre need only be a unit in the ambient valued field. -/
theorem translated_derivative {x t : K} (ht : v t = 1) (hx : P.eval x = 0)
    (hz : v (x/t - 1) < 1) (h0 : P.eval t ≠ 0)
    (hj : v ((translated P t).coeff j) = 1)
    (hlo : ∀ i < j, v ((translated P t).coeff i) ≤ v (P.eval t))
    (hhi : ∀ i, j < i → v ((translated P t).coeff i) ≤ 1)
    (hjpos : 0 < j) (htame : v (j:K) = 1) :
    v (P.derivative.eval x)^j = v (P.eval t)^(j-1) := by
  have ht' : t ≠ 0 := fun e => zero_ne_one (by simpa only [e,map_zero] using ht)
  have he : (C t * (1 + X)).eval (x/t-1) = x := by
    rw [eval_mul,eval_C,eval_add,eval_one,eval_X,add_sub_cancel,mul_div_cancel₀ _ ht']
  have hc : (translated P t).coeff 0 = P.eval t := by
    simp [translated, coeff_zero_eq_eval_zero, eval_comp]
  have hr : (translated P t).eval (x/t-1) = 0 := by
    rw [translated,eval_comp,he,hx]
  have hd := (derivative_edge hv hz hr (hc ▸ h0) hj (hc ▸ hlo) hhi hjpos htame).2
  rw [hc,translated,derivative_comp,eval_mul,eval_comp,he,map_mul] at hd
  simpa [ht] using hd

end Schinzel.FiniteContact
