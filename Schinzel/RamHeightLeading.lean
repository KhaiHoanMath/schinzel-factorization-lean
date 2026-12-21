module

public import Schinzel.RamHeightUniform
public import Schinzel.FiniteContactGroups

@[expose] public section

/-!
# Heights of the transverse derivative and the leading jet

Use the original Laurent terms, including their monomial factor.
These are precisely the quantities occurring in the finite-place
contact argument.
-/

noncomputable section
namespace Schinzel.Critical
open Arch FiniteContact FiniteJet Real Finset

variable {K ι α : Type*} [Field K] {s : Finset ι} {a b : ι → ℤ} {c : ι → K}
  {T S : K} {B C : ℕ} {H : ℝ}

theorem Centre.order [CharZero K] (h : Centre s a b c T S)
    (ha : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0) : ∃ j, Order s a b c T S j := by
  have hne : s.Nonempty := by
    by_contra! he
    exact h.transverse (by rw [he,sum_empty])
  have hn (i : ι) (hi : i ∈ s) : weight a b c T S i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hc _ hi) (zpow_ne_zero _ h.nonzero_t)) (zpow_ne_zero _ h.nonzero_s)
  obtain ⟨k,hk,hs,hz,hl,_⟩ := first_jet hne ha hn h.on_curve h.critical
  exact ⟨k+1,by omega,hs,fun i hi => hz i (by omega),hl⟩

namespace Chart
variable [NumberField K] (D : Critical.Chart s a b B C)

theorem height_term (h : Centre s a b c T S) (i : ι) (hi : i ∈ s) :
    pointHeight (weight a b c T S i) ≤ pointHeight (c i) + D.mass T S := by
  rw [weight,mul_assoc,D.ha i hi,D.hb i hi,← D.monomial h.nonzero_t h.nonzero_s]
  refine (height_mul _ _).trans (add_le_add le_rfl ((height_mul _ _).trans ?_))
  rw [height_zpow,height_zpow]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (D.hp _ hi)) (pointHeight_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (D.hq _ hi)) (pointHeight_nonneg _))

theorem height_terms (h : Centre s a b c T S) :
    ∑ i ∈ s, pointHeight (weight a b c T S i) ≤
      (∑ i ∈ s, pointHeight (c i)) + s.card * D.mass T S := by
  refine (sum_le_sum (D.height_term h)).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]

def leadingCost (s : Finset ι) (c : ι → K) (H : ℝ) : ℝ :=
  2 * (log s.card + ∑ i ∈ s, pointHeight (c i)) +
    s.card * (H + s.card * (H + log (1+s.card)))

theorem derivative_and_jet (h : Centre s a b c T S)
    (hH : 0 ≤ H) (ha : ∀ i ∈ s, ‖(a i : ℂ)‖ ≤ exp H)
    (hb : ∀ i ∈ s, ‖(b i : ℂ)‖ ≤ exp H) {j : ℕ} (hj : j ≤ s.card) :
    pointHeight (transverse s a b c T S) + pointHeight (jet s a (weight a b c T S) j) ≤
      leadingCost s c H + 2 * s.card * D.mass T S := by
  have hw (i : ι) (hi : i ∈ s) : log⁺ ‖b i‖ ≤ H := by
    rw [posLog_eq_log_max_one (norm_nonneg _)]
    apply (log_le_iff_le_exp (lt_max_of_lt_left zero_lt_one)).mpr
    exact max_le (one_le_exp_iff.mpr hH)
      (by simpa only [Complex.norm_intCast,Int.norm_eq_abs] using hb i hi)
  have hd := height_sum_weighted (weight a b c T S) hw
  have hl := height_sum_weighted (s := s) (weight a b c T S)
    (e := fun i => Ring.choose (a i) j) fun i hi => log_choose hH (ha i hi) hj
  refine (add_le_add hd hl).trans ?_
  unfold leadingCost
  linarith only [D.height_terms h]

theorem sum_derivative_and_jet [Fintype α] {t u : α → K} {j : α → ℕ}
    (hinj : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0)
    (htu : Function.Injective (fun r => (t r,u r)))
    (h : ∀ r, Centre s a b c (t r) (u r)) (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, ‖(a i : ℂ)‖ ≤ exp H)
    (hb : ∀ i ∈ s, ‖(b i : ℂ)‖ ≤ exp H) (hj : ∀ r, j r ≤ s.card) :
    ∑ r, (pointHeight (transverse s a b c (t r) (u r)) +
      pointHeight (jet s a (weight a b c (t r) (u r)) (j r))) ≤
      Fintype.card α * leadingCost s c H + 2 * s.card * D.total c H := by
  refine (sum_le_sum fun r _ => D.derivative_and_jet (h r) hH ha hb (hj r)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (D.total_height hinj hc htu h hH ha)
    (by positivity))

end Chart
end Schinzel.Critical
