module

public import Schinzel.FiniteContactRadius
public import Schinzel.FiniteContactValues

@[expose] public section

/-!
# Assignment to a critical point

The point selected by the local argument is expressed here in
absolute torus coordinates. The strict inequality in the second
coordinate ensures that a single application of the grouped estimate
suffices, even when other roots have been assigned to the same point.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Finset FiniteJet Real

variable {K ι κ : Type*} [Field K] {s : Finset ι} {a b : ι → ℤ} {c : ι → K}
  {x t u z r : K} {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {ρ : ℝ}

def values (a : ι → ℤ) (c : ι → K) (x : K) (i : ι) := c i * x ^ a i

structure Assigned (v : AbsoluteValue K ℝ) (s : Finset ι) (a b : ι → ℤ)
    (c : ι → K) (x t u : K) : Prop where
  centre : t ≠ 0
  distinct : x ≠ t
  close : v (x/t-1) < 1
  near : v (u-1) < 1
  curve : ∑ i ∈ s, weight a b c t u i = 0
  critical : slope s a (weight a b c t u) = 0
  smooth : transverse s a b c t u ≠ 0
  small : ∀ i ∈ s, v (c i * t ^ a i) * v (u-1) < v (transverse s a b c t u)

theorem returned (a b : ι → ℤ) (c : ι → K) (x z u r : K) :
    weight a b (fun i => r * values a c x i) z u =
      fun i => r * weight a b c (x*z) u i := by
  funext i
  rw [weight,weight,values,mul_zpow]
  ring

include hv

private theorem critical_distinct (hr : r ≠ 0) (hw : ∀ i ∈ s, v (r * values a c x i) ≤ 1)
    (h0 : ∑ i ∈ s, values a c x i = 0) (ha : response s a c x ≠ 0)
    (hb : slope s b (values a c x) ≠ 0) (hr' : ρ < 1)
    (hp : CriticalPair v s a b (fun i => r * values a c x i) z u ρ) : z ≠ 1 := by
  intro he
  subst z
  let w := fun i => r * values a c x i
  have hu : u ≠ 1 := by
    intro he
    have h := hp.critical
    have hw1 : weight a b (fun i => r * values a c x i) 1 1 =
        fun i => r * values a c x i := by funext i; simp [weight]
    rw [he,hw1,slope_scale] at h
    exact mul_ne_zero hr ha h
  have hA : slope s b w ≠ 0 := by rw [show w = _ from rfl,slope_scale]; exact mul_ne_zero hr hb
  have hsmall : v (u-1) < v (slope s b w) :=
    hp.second.trans_lt (mul_lt_of_lt_one_right (v.pos hA) hr')
  have hzero : ∑ i ∈ s, w i = 0 := by unfold w; rw [← mul_sum,h0,mul_zero]
  have he := first_order hv s w b zero_le_one hw hzero hp.unitU (by rw [one_mul]; exact hsmall)
  have hc : ∑ i ∈ s, w i * u ^ b i = 0 := by
    simpa only [weight,one_zpow,mul_one,w] using hp.onCurve
  rw [hc,map_zero] at he
  exact (mul_pos (v.pos hA) (v.pos (sub_ne_zero.mpr hu))).ne he

theorem assignment (hx : x ≠ 0) (hr : r ≠ 0) (hw : ∀ i ∈ s, v (r * values a c x i) ≤ 1)
    (h0 : ∑ i ∈ s, values a c x i = 0) (ha : response s a c x ≠ 0)
    (hb : slope s b (values a c x) ≠ 0) (hr' : ρ < 1)
    (hp : CriticalPair v s a b (fun i => r * values a c x i) z u ρ) :
    Assigned v s a b c x (x*z) u ∧ v (x*z/x-1) ≤ ρ := by
  have hz := critical_distinct hv hr hw h0 ha hb hr' hp
  have hzn : z ≠ 0 := fun h => zero_ne_one (by simpa only [h,map_zero] using hp.unitZ)
  have hA : slope s b (fun i => r * values a c x i) ≠ 0 := by
    rw [slope_scale];exact mul_ne_zero hr hb
  have hsmall := hp.second.trans_lt (mul_lt_of_lt_one_right (v.pos hA) hr')
  have hunit : v (slope s b (fun i => r * values a c x i)) ≤ 1 := by
    apply bound_sum hv zero_le_one
    intro i hi
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (integral_int hv _)).trans (hw i hi)
  have hs := hp.smooth
  rw [returned,slope_scale,map_mul] at hs
  have he : v (r * transverse s a b c (x*z) u) =
      v (slope s b (fun i => r * values a c x i)) := by
    rw [map_mul]; exact hs
  refine ⟨⟨mul_ne_zero hx hzn,?_,?_,hsmall.trans_le hunit,?_,?_,?_,?_⟩,?_⟩
  · intro h
    exact hz (mul_left_cancel₀ hx (h.symm.trans (mul_one x).symm))
  · rw [show x/(x*z) = z⁻¹ by field_simp,inv_distance hp.unitZ]
    exact hp.first.trans_lt hr'
  · have h := hp.onCurve
    rw [returned,← mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left hr
  · have h := hp.critical
    rw [returned,slope_scale] at h
    exact (mul_eq_zero.mp h).resolve_left hr
  · intro h
    rw [h,mul_zero,map_zero] at he
    exact (v.pos hA).ne he
  · intro i hi
    have hwi : v r * v (c i * (x*z)^a i) ≤ 1 := by
      rw [mul_zpow,← mul_assoc,map_mul,map_zpow₀,hp.unitZ,one_zpow,mul_one,← map_mul]
      exact hw i hi
    apply lt_of_mul_lt_mul_left _ (v.nonneg r)
    rw [← mul_assoc,← map_mul v r (transverse _ _ _ _ _ _)]
    exact (mul_le_of_le_one_left (v.nonneg _) hwi).trans_lt (hsmall.trans_eq he.symm)
  · rw [mul_div_cancel_left₀ _ hx]
    exact hp.first

end Schinzel.FiniteContact
