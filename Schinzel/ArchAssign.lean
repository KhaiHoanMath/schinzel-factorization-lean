module

public import Schinzel.ArchData
public import Schinzel.ArchScaleData

@[expose] public section

/-!
# Assigning one exceptional root to a critical point
-/

namespace Schinzel.Arch
open Real Finset

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {N C H A D : ℝ} {x z w : ℂ} {q : Chart ι} {R : Mark ι} {V : Finset (Mark ι)}

theorem ChartData.mass_bound (hd : Direction s n c N C H) (hq : ChartData s n c N C H A x q)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : (q.lift N x z w).mass s n c ≤ exp A := by
  have hC := hd.pos
  refine le_trans ?_ hq.upper
  have hh : 1 ≤ (1+C)^2 := one_le_pow₀ (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) hh) (exp_pos _).le)
  rw [Mark.mass,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [lift_coeff,norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_))
  rw [norm_mul,norm_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans (hd.frequencies i hi))
    ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (hq.frequencies i hi))

/-- All inequalities needed for the two assignments at once. -/
structure Assigned (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) (N C H A D : ℝ)
    (x z w : ℂ) (R : Mark ι) : Prop where
  chart : ChartData s n c N C H A x R.chart
  lift : R.chart.lift N x z w = R
  critical : R.Critical s n c
  width : R.chart.ℓ ≠ 0
  small : ‖z‖ ≤ exp (-(400*s.card*A+D))
  growth : ‖w‖ ≤ exp (20*A) * ‖z‖
  lower : exp (-A)/2 ≤ ‖R.transverse s n c * R.chart.ℓ‖
  loss_le : loss s n c N x ≤ allowance s.card A D +
    s.card*log (exp (-(400*s.card*A+D))/‖z‖)

theorem RootData.assign (hd : Direction s n c N C H) (hr : RootData s n c N C H A x V)
    (hD : 0 ≤ D) (he : allowance s.card A D < loss s n c N x) :
    ∃ R ∈ V, ∃ z w, Assigned s n c N C H A D x z w R := by
  obtain ⟨q,hq,hV⟩ := hr.chart ((allowance_ge _ (zero_le_one.trans hr.budget) hD).trans_lt he)
  obtain ⟨u,g,K,hg,hK,hgap,hu,hsep,hfac,hsub⟩ := hq.gap
  obtain ⟨φ,_,hφ⟩ := local_sum hr.budget hd.pos hg hK hgap hd.frequencies hq.frequencies
    hu hsep hr.root hr.simple hfac hsub hq.lower hq.upper
  have h := hφ (400*s.card*A+D) (le_add_of_nonneg_right hD)
  obtain ⟨z,w,hz,hw,hf,hx,hy,hl⟩ := h.select (by
    simpa only [bidiscSum_zero,Pi.mul_apply,loss,normalized] using he)
  have hy' : exp (-A)/2 ≤ ‖bidiscSum s (freq n N) (q.trans n)
      (terms n c x * q.trans n) z w‖ := by
    apply le_trans _ hy
    simp only [bidiscSum_zero,Pi.mul_apply]
    exact div_le_div_of_nonneg_right hq.lower (by norm_num)
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hy')
  obtain ⟨hc,hc'⟩ := lift_critical (zero_lt_one.trans_le hd.scale) hr.nonzero hf hx hn
  rw [hc'] at hn hy'
  refine ⟨q.lift N x z w,hV _ rfl hc,z,w,hq,rfl,hc,right_ne_zero_of_mul hn,hz,hw,hy',?_⟩
  simpa only [bidiscSum_zero,Pi.mul_apply,loss,normalized] using hl

end Schinzel.Arch
