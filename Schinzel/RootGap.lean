module

public import Schinzel.Laurent
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Local bounds from gaps between exponents

Isolating the highest monomial at a root gives a bound for the M-th
power of its absolute value, where M is any lower bound on the gap
between the two highest exponents. At a finite place the bound involves
only the coefficient ratios.
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial

variable {K L : Type*} [Field K] [Field L] {n M : ℕ} {a : Vec n} {J : Laurent K n}
  {φ : K →+* L} {z : Lˣ} {ν : AbsoluteValue L ℝ} {B : ℝ}

private theorem exists_top_gap (hJ : J ≠ 0)
    (hsep : ∀ v ∈ J.coeff.support, ∀ w ∈ J.coeff.support, v ≠ w →
      M ≤ (line a v - line a w).natAbs) :
    ∃ v ∈ J.coeff.support, ∀ w ∈ J.coeff.support, v ≠ w →
      (M : ℤ) ≤ line a v - line a w := by
  have hn := Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hJ)
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ (line a) hn
  refine ⟨v, hv, fun w hw hne => ?_⟩
  rw [← Int.natAbs_of_nonneg (sub_nonneg.mpr (hmax w hw))]
  exact_mod_cast hsep v hv w hw hne

/-- Evaluating after specialization gives a sum indexed by the original support. -/
theorem eval₂_spec_sum (φ : K →+* L) (z : Lˣ) (a : Vec n) (J : Laurent K n) :
    eval₂ φ z (spec a J) = ∑ w ∈ J.coeff.support, φ (J.coeff w) * (z : L) ^ line a w := by
  conv => lhs; rw [← AddMonoidAlgebra.sum_coeff_single J, Finsupp.sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [spec_single, single_eq_C_mul_T, eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
  rfl

/-- Divide by the leading term and multiply by z^M. Every term other
than the leading one now has a nonpositive exponent. -/
private theorem root_gap_sum (v : Vec n) (hv : v ∈ J.coeff.support)
    (hsep : ∀ w ∈ J.coeff.support, v ≠ w → (M : ℤ) ≤ line a v - line a w)
    (hz : eval₂ φ z (spec a J) = 0)
    (hr : ∀ w ∈ J.coeff.support, ν (φ (J.coeff w / J.coeff v)) ≤ B)
    (hle : 1 ≤ ν (z : L)) :
    ∃ (S : Finset (Vec n)) (F : Vec n → L), S.card ≤ J.coeff.support.card ∧
      ν (z : L) ^ M = ν (∑ w ∈ S, F w) ∧ ∀ w ∈ S, ν (F w) ≤ B := by
  classical
  let e (w : Vec n) := line a w + ((M : ℤ) - line a v)
  let F (w : Vec n) := φ (J.coeff w / J.coeff v) * (z : L) ^ e w
  rw [eval₂_spec_sum] at hz
  have he : ∑ w ∈ J.coeff.support, F w = 0 := by
    have h := congrArg (fun x : L => x * ((φ (J.coeff v))⁻¹ * (z : L) ^ ((M : ℤ) - line a v))) hz
    rw [zero_mul, Finset.sum_mul] at h
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) h
    dsimp only [F, e]
    rw [map_div₀, div_eq_mul_inv, zpow_add₀ z.ne_zero, mul_mul_mul_comm]
  refine ⟨J.coeff.support.erase v, F, Finset.card_erase_le, ?_, ?_⟩
  · have h : F v = (z : L) ^ M := by
      dsimp only [F, e]
      rw [div_self (Finsupp.mem_support_iff.mp hv), map_one, one_mul,
        show line a v + ((M : ℤ) - line a v) = M from by omega, zpow_natCast]
    rw [← Finset.add_sum_erase _ _ hv, h] at he
    rw [← map_pow, eq_neg_of_add_eq_zero_left he, ν.map_neg]
  · intro w hw
    obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
    have hm := hsep w hw hne.symm
    have hdeg : e w ≤ 0 := by unfold e; omega
    dsimp only [F]
    rw [map_mul, map_zpow₀]
    exact (mul_le_of_le_one_right (ν.nonneg _) (zpow_le_one_of_nonpos₀ hle hdeg)).trans (hr w hw)

/-- The separation of the leading monomial alone suffices. -/
theorem root_gap_bound_at_top (v : Vec n) (hv : v ∈ J.coeff.support)
    (hsep : ∀ w ∈ J.coeff.support, v ≠ w → (M : ℤ) ≤ line a v - line a w)
    (hz : eval₂ φ z (spec a J) = 0) (hB : 1 ≤ B)
    (hr : ∀ w ∈ J.coeff.support, ν (φ (J.coeff w / J.coeff v)) ≤ B) :
    ν (z : L) ^ M ≤ J.coeff.support.card * B := by
  have hb := zero_le_one.trans hB
  rcases le_total (ν (z : L)) 1 with h|h
  · have hc : 1 ≤ (J.coeff.support.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (show J.coeff.support.Nonempty from ⟨v, hv⟩)
    exact ((pow_le_one₀ (ν.nonneg _) h).trans hB).trans (le_mul_of_one_le_left hb hc)
  obtain ⟨S, F, hS, he, hF⟩ := root_gap_sum v hv hsep hz hr h
  rw [he]
  refine (ν.sum_le S F).trans ((S.sum_le_card_nsmul _ B hF).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hb

/-- A local root bound improving with the separation of exponents. -/
theorem root_gap_bound (hJ : J ≠ 0)
    (hsep : ∀ v ∈ J.coeff.support, ∀ w ∈ J.coeff.support, v ≠ w →
      M ≤ (line a v - line a w).natAbs)
    (hz : eval₂ φ z (spec a J) = 0) (hB : 1 ≤ B)
    (hr : ∀ v ∈ J.coeff.support, ∀ w ∈ J.coeff.support, ν (φ (J.coeff v / J.coeff w)) ≤ B) :
    ν (z : L) ^ M ≤ J.coeff.support.card * B := by
  obtain ⟨v, hv, hm⟩ := exists_top_gap hJ hsep
  exact root_gap_bound_at_top v hv hm hz hB (fun w hw => hr w hw v hv)

/-- For a nonarchimedean absolute value the support cardinality
disappears from the bound. -/
theorem root_gap_bound_nonarchimedean (hJ : J ≠ 0)
    (hsep : ∀ v ∈ J.coeff.support, ∀ w ∈ J.coeff.support, v ≠ w →
      M ≤ (line a v - line a w).natAbs)
    (hz : eval₂ φ z (spec a J) = 0) (hB : 1 ≤ B)
    (hr : ∀ v ∈ J.coeff.support, ∀ w ∈ J.coeff.support, ν (φ (J.coeff v / J.coeff w)) ≤ B)
    (hna : IsNonarchimedean ν) : ν (z : L) ^ M ≤ B := by
  rcases le_total (ν (z : L)) 1 with h|h
  · exact (pow_le_one₀ (ν.nonneg _) h).trans hB
  obtain ⟨v, hv, hm⟩ := exists_top_gap hJ hsep
  obtain ⟨S, F, _, he, hF⟩ := root_gap_sum v hv hm hz (fun w hw => hr w hw v hv) h
  rw [he]
  rcases S.eq_empty_or_nonempty with hS|hS
  · rw [hS, Finset.sum_empty, map_zero]
    exact zero_le_one.trans hB
  exact (hna.apply_sum_le_sup hS).trans (Finset.sup'_le _ _ hF)

end Schinzel
