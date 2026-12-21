module

public import Schinzel.ArchAssign

@[expose] public section

/-!
# The second assignment

The logarithmic shift ζ is nonzero. In the case S = 1 this follows
from simplicity of the original root. In the other case the transverse
estimate prevents the centre from being a root.
-/

namespace Schinzel.Arch
open Real Finset

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {N C H A D : ℝ} {x z w : ℂ} {R : Mark ι} {V : Finset (Mark ι)}

theorem Mark.ne_root (hr : RootData s n c N C H A x V) (hc : R.Critical s n c)
    (hne : R.Near s n c) : x ≠ R.T := by
  intro he
  subst x
  by_cases hS : R.S = 1
  · have h := hc.2.2.2.1
    simp only [Mark.coeff,hS,one_zpow,mul_one] at h
    apply hr.simple
    simp only [normalized,freq,← mul_div_assoc,← sum_div,h,zero_div]
  · have hp := div_pos (mul_pos (norm_pos_iff.mpr hc.2.2.2.2)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hS))) (show (0:ℝ) < 2 by norm_num)
    have hh := hp.trans_le hne.2
    rw [hr.root,norm_zero] at hh
    exact lt_irrefl _ hh

theorem Assigned.coarse (hd : Direction s n c N C H) (hA : 1 ≤ A) (hD : 0 ≤ D)
    (ha : Assigned s n c N C H A D x z w R) :
    ‖z‖ ≤ 1 ∧ ‖w‖ ≤ exp (-D) :=
  coarse_scales hA hd.terms_pos hD le_rfl ha.small ha.growth

theorem Assigned.near (hd : Direction s n c N C H) (hA : 1 ≤ A)
    (ha : Assigned s n c N C H A (10*H) x z w R) :
    R.Near s n c := by
  have hD : 0 ≤ 10*H := by linarith [hd.height]
  obtain ⟨hz,hw⟩ := ha.coarse hd hA hD
  have hm := ha.chart.mass_bound hd hz (hw.trans (exp_le_one_iff.mpr (by linarith)))
  rw [ha.lift] at hm
  have hξ := fine_transverse hA hd.terms_pos hd.height le_rfl ha.small ha.growth ha.chart.width
  have hl := ha.lower
  rw [norm_mul] at hl
  obtain ⟨hs,hξ',herr⟩ := fine_error hA hd.height hξ hm
    (hl.trans (mul_le_mul_of_nonneg_left ha.chart.width (norm_nonneg _)))
  have he : R.S = Complex.exp (R.chart.ℓ*w) := (congrArg Mark.S ha.lift).symm
  exact ⟨⟨_,he,fun i hi => (mul_le_mul_of_nonneg_right (ha.chart.indices i hi)
    (norm_nonneg _)).trans hs⟩,Mark.value_lower ha.critical he ha.chart.indices hs hξ' herr⟩

theorem RootData.fine (hd : Direction s n c N C H) (hr : RootData s n c N C H A x V)
    (he : allowance s.card A (10*H) < loss s n c N x) :
    ∃ R ∈ V, ∃ ζ : ℂ, R.Critical s n c ∧ R.Near s n c ∧ ζ ≠ 0 ∧
      ‖ζ‖ ≤ exp (-(2*H)) ∧ x = R.T * Complex.exp ζ ∧
      loss s n c N x ≤ allowance s.card A (10*H) +
        s.card*log (exp (-(2*H))/‖ζ‖) := by
  obtain ⟨R,hR,z,w,ha⟩ := hr.assign hd (by linarith [hd.height]) he
  have hn := ha.near hd hr.budget
  let ζ := -(z/(N:ℂ) + R.chart.d*w)
  have hx : x = R.T * Complex.exp ζ := by
    have h := lift_recover R.chart N x z w
    rw [ha.lift] at h
    exact h
  have hζ : ζ ≠ 0 := fun h => Mark.ne_root hr ha.critical hn (by simpa [h] using hx)
  obtain ⟨hz,hl⟩ := fine_weight hζ ha.small (fine_shift hr.budget hd.terms_pos hd.height
    hd.scale le_rfl ha.growth ha.chart.offset)
  exact ⟨R,hR,ζ,ha.critical,hn,hζ,hz,hx,ha.loss_le.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)))⟩

end Schinzel.Arch
