module

public import Schinzel.ArchGrouped

@[expose] public section

/-!
# Two-scale estimate for a family of distinct complex roots

All roots pay for the coarse scale. Only roots assigned to a critical
point pay the additional cost of the finer scale, and the remaining
logarithmic weights are summed over critical points.
-/

namespace Schinzel.Arch
open Real Finset

variable {ι κ : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {N C H D : ℝ} {x : κ → ℂ} {A : κ → ℝ} {u : Finset κ} {V : Finset (Mark ι)}

private theorem positive_part (u : Finset κ) (f g : κ → ℝ) :
    ∑ i ∈ u, f i ≤ (∑ i ∈ u, g i) +
      ∑ i ∈ u with g i < f i, (f i - g i) := by
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  rw [← sum_filter_add_sum_filter_not u (fun i => g i < f i) (fun i => f i - g i)]
  exact add_le_of_nonpos_right (sum_nonpos fun i hi =>
    sub_nonpos.mpr (not_lt.mp (mem_filter.mp hi).2))

theorem two_scales (hd : Direction s n c N C H) (hD : 0 ≤ D) (hx : Set.InjOn x u)
    (hr : ∀ k ∈ u, RootData s n c N C H (A k) (x k) V) :
    ∑ k ∈ u, loss s n c N (x k) ≤
      (∑ k ∈ u, allowance s.card (A k) D) +
      coarseCost V s.card C D * (30*s.card*H) +
      s.card * ∑ R ∈ V, R.cost s n c H := by
  let b := u.filter fun k => allowance s.card (A k) D < loss s n c N (x k)
  have hb : b ⊆ u := filter_subset _ _
  have hcount : (b.card:ℝ) ≤ coarseCost V s.card C D :=
    grouped_count hd hD (hx.mono hb) (fun k hk => hr k (hb hk))
      fun k hk => (mem_filter.mp hk).2
  have h₁ := positive_part u (fun k => loss s n c N (x k)) (fun k => allowance s.card (A k) D)
  have h₂ := positive_part b (fun k => loss s n c N (x k))
    (fun k => allowance s.card (A k) (10*H))
  have h₃ := grouped_loss hd (hx.mono ((filter_subset
    (fun k => allowance s.card (A k) (10*H) < loss s n c N (x k)) b).trans hb))
    (fun k hk => hr k (hb (mem_filter.mp hk).1)) (fun k hk => (mem_filter.mp hk).2)
  have h₄ : (∑ k ∈ b, allowance s.card (A k) (10*H)) -
      (∑ k ∈ b, allowance s.card (A k) D) ≤ coarseCost V s.card C D * (30*s.card*H) := by
    have hH := zero_le_one.trans hd.height
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcount (by positivity))
    rw [← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun k hk => ?_
    unfold allowance
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hD]
  rw [sum_sub_distrib] at h₁
  change _ ≤ _ + ((∑ k ∈ b, loss s n c N (x k)) - ∑ k ∈ b, allowance s.card (A k) D) at h₁
  linarith only [h₁,h₂,h₃,h₄]

end Schinzel.Arch
