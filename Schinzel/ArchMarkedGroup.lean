module

public import Schinzel.ArchMark

@[expose] public section

/-!
# The group estimate in logarithmic coordinates
-/

namespace Schinzel.Arch
open Finset Real Metric

variable {ι κ : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {R : Mark ι} {H : ℝ}

namespace Mark

/-- The two estimates needed at a point reached at the finer scale. -/
def Near (R : Mark ι) (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) : Prop :=
  (∃ ξ, R.S = Complex.exp ξ ∧ ∀ i ∈ s, ‖(R.chart.m i:ℂ)‖ * ‖ξ‖ ≤ 1) ∧
    ‖R.transverse s n c‖ * ‖R.S-1‖ / 2 ≤ ‖∑ i ∈ s, terms n c R.T i‖

theorem series_bound (hH : 1 ≤ H) (hn : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H)
    (hnear : R.Near s n c) (z : ℂ) (hz : z ∈ closedBall 0 (2*exp (-(2*H)))) :
    ‖R.series s n c z‖ ≤ (1 + R.mass s n c) * exp 2 := by
  obtain ⟨ξ,hS,hξ⟩ := hnear.1
  have hz' : exp H * ‖z‖ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (exp_pos H).le).trans ?_
    rw [mul_left_comm,← exp_add,show H + -(2*H) = -H by ring,exp_neg]
    exact mul_inv_le_one_of_le₀ (by linarith [add_one_le_exp H]) (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (exp_pos _).le)
  rw [mass,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hnz : ‖(n i:ℂ)*z‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hn i hi) (norm_nonneg _)).trans hz'
  have hmξ : ‖-(R.chart.m i*ξ)‖ ≤ 1 := by rw [norm_neg,norm_mul]; exact hξ i hi
  rw [R.reverse_coeff n c hS,mul_assoc,← Complex.exp_add,norm_mul,Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((Complex.re_le_norm _).trans
    ((norm_add_le _ _).trans (by linarith only [hnz,hmξ])))) (norm_nonneg _)

theorem group_loss (hH : 1 ≤ H) (hn : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H)
    (hinj : Set.InjOn n s) (hne : ∃ i ∈ s, c i ≠ 0)
    (hc : R.Critical s n c) (hnear : R.Near s n c) {u : Finset κ} {x ζ : κ → ℂ}
    (hx : Set.InjOn x u) (hz : ∀ k ∈ u, ζ k ≠ 0 ∧ ‖ζ k‖ ≤ exp (-(2*H)) ∧
      x k = R.T * Complex.exp (ζ k) ∧ (∑ i ∈ s, terms n c (x k) i) = 0) :
    ∑ k ∈ u, log (exp (-(2*H))/‖ζ k‖) ≤ R.cost s n c H := by
  have hi : Set.InjOn ζ u := by
    intro i hi j hj he
    apply hx hi hj
    rw [(hz i hi).2.2.1,(hz j hj).2.2.1,he]
  have hf : Differentiable ℂ (R.series s n c) := exponentialSum_differentiable _ _ _
  have hm := R.mass_nonneg s n c
  obtain ⟨hj,hord,hne'⟩ := R.order_spec hc.1 hinj hne
  have h := group_taylor (exp_pos _) (by positivity) hf.differentiableOn
    (series_bound hH hn hnear) hord hne' hi fun k hk => by
      obtain ⟨hnz,hζ,he,hf⟩ := hz k hk
      exact ⟨hnz,hζ,by rw [series_eq,← he,hf]⟩
  rw [log_mul (by positivity) (by positivity),log_exp,
    log_mul (by norm_num) (by positivity),log_exp] at h
  have hle : (R.order s n c:ℝ) ≤ s.card := by exact_mod_cast hj.le
  unfold cost
  linarith only [h,mul_le_mul_of_nonneg_right hle (show 0 ≤ H by linarith),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (R.order s n c)) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
    taylor_loss hc hinj hne (fun _ => hnear.2)]

end Mark
end Schinzel.Arch
