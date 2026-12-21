module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Weighted estimates from level sets

For the rounding convolution we know an unweighted bound on each
restriction of its output. Integrating over the level sets of the
desired weight avoids the use of a dyadic decomposition.
-/

noncomputable section
open Finset MeasureTheory

namespace Schinzel.Grid

private def slab (w x : ℝ) : ℝ → ℝ := (Set.Ioc 0 w).indicator fun _ => x

private theorem slab_integrable (w x : ℝ) : Integrable (slab w x) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact integrableOn_const (by simp)

private theorem slab_integral {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    (∫ t, slab w x t) = w * x := by
  rw [slab, integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le hw,
    sub_zero, smul_eq_mul]

variable {ι τ : Type*}

/-- Distributional comparison on two potentially different index sets.
A fixed error incurs the largest output weight just once. -/
theorem weighted_of_levels (S : Finset ι) (T : Finset τ) (w f : ι → ℝ) (v g : τ → ℝ)
    {M R : ℝ} (hM : 0 ≤ M) (hw : ∀ i ∈ S, 0 ≤ w i) (hv : ∀ j ∈ T, 0 ≤ v j)
    (h : ∀ t : ℝ, 0 < t →
      (∑ i ∈ S with t ≤ w i, f i) ≤ (if t ≤ M then R else 0) +
        ∑ j ∈ T with t ≤ v j, g j) :
    (∑ i ∈ S, w i * f i) ≤ M * R + ∑ j ∈ T, v j * g j := by
  have hf (i : ι) (_ : i ∈ S) := slab_integrable (w i) (f i)
  have hg (j : τ) (_ : j ∈ T) := slab_integrable (v j) (g j)
  have he : (fun t => ∑ i ∈ S, slab (w i) (f i) t) ≤
      fun t => slab M R t + ∑ j ∈ T, slab (v j) (g j) t := by
    intro t
    by_cases ht : 0 < t
    · simpa only [slab, Set.indicator, Set.mem_Ioc, ht, true_and, sum_filter] using h t ht
    · simp [slab, Set.indicator, ht]
  have l := integral_mono (integrable_finsetSum _ hf)
    ((slab_integrable M R).add (integrable_finsetSum _ hg)) he
  simp only [Pi.add_apply] at l
  rw [integral_finsetSum _ hf, integral_add (slab_integrable M R) (integrable_finsetSum _ hg),
    integral_finsetSum _ hg, slab_integral hM] at l
  convert l using 1
  · exact sum_congr rfl fun i hi => (slab_integral (hw i hi) _).symm
  · exact congrArg (M * R + ·) (sum_congr rfl fun j hj => (slab_integral (hv j hj) _).symm)

end Schinzel.Grid
