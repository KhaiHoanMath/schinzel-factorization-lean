module

public import Schinzel.FiniteContactCoordinates

@[expose] public section

/-!
# A nearby critical point from a single Laurent jet

Write wᵢ for integral monomial values whose sum vanishes. The
quantitative estimate involves their kth moment, the transverse
slope, and k factorial. The two monomial shifts clearing the Laurent
denominators need not be bounded.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Finset FiniteJet

variable {K ι : Type*} [Field K] {s : Finset ι} {a b : ι → ℤ} {w : ι → K}
  {m n : ℤ} {k : ℕ} {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {ρ : ℝ}

def slope (s : Finset ι) (a : ι → ℤ) (w : ι → K) :=
  ∑ i ∈ s, w i * (a i:K)

def shifted (a : ι → ℤ) (m : ℤ) (i : ι) := (a i-m).toNat

theorem sum_shifted (hm : ∀ i ∈ s, m ≤ a i) (hzero : ∑ i ∈ s, w i = 0) :
    ∑ i ∈ s, w i * (shifted a m i:K) = slope s a w := by
  have hcast (i : ι) (hi : i ∈ s) : (shifted a m i:K) = (a i:K) - m := by
    rw [← Int.cast_natCast,shifted,Int.toNat_of_nonneg (sub_nonneg.mpr (hm i hi)),Int.cast_sub]
  rw [sum_congr rfl (fun i hi => congrArg (w i * ·) (hcast i hi))]
  simp only [slope,mul_sub,sum_sub_distrib,← sum_mul,hzero,zero_mul,sub_zero]

theorem moved_weight (hm : ∀ i ∈ s, m ≤ a i) (hn : ∀ i ∈ s, n ≤ b i)
    {z u : K} (hz : z ≠ 0) (hu : u ≠ 0) {i : ι} (hi : i ∈ s) :
    weight a b w z u i = (z^m * u^n) * moved (shifted a m) (shifted b n) w z u i := by
  have he : z^m * z^(shifted a m i) = z^a i := by
    rw [← zpow_natCast,shifted,Int.toNat_of_nonneg (sub_nonneg.mpr (hm i hi)),
      ← zpow_add₀ hz,add_sub_cancel]
  have he' : u^n * u^(shifted b n i) = u^b i := by
    rw [← zpow_natCast,shifted,Int.toNat_of_nonneg (sub_nonneg.mpr (hn i hi)),
      ← zpow_add₀ hu,add_sub_cancel]
  rw [weight,moved,← he,← he']
  ring

theorem slope_shifted (hm : ∀ i ∈ s, m ≤ a i) (hn : ∀ i ∈ s, n ≤ b i)
    {z u : K} (hz : z ≠ 0) (hu : u ≠ 0)
    (l : ι → ℤ) :
    slope s l (weight a b w z u) =
      (z^m * u^n) * slope s l (moved (shifted a m) (shifted b n) w z u) := by
  rw [slope,slope,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [moved_weight hm hn hz hu hi,mul_assoc]

/-- An assignment in multiplicative coordinates relative to the root. -/
structure CriticalPair (v : AbsoluteValue K ℝ) (s : Finset ι) (a b : ι → ℤ)
    (w : ι → K) (z u : K) (ρ : ℝ) : Prop where
  first : v (z-1) ≤ ρ
  second : v (u-1) ≤ v (slope s b w) * ρ
  unitZ : v z = 1
  unitU : v u = 1
  onCurve : ∑ i ∈ s, weight a b w z u i = 0
  critical : slope s a (weight a b w z u) = 0
  smooth : v (slope s b (weight a b w z u)) = v (slope s b w)

include hv

theorem nearby_shifted [CharZero K] [IsAlgClosed K]
    (hm : ∀ i ∈ s, m ≤ a i) (hn : ∀ i ∈ s, n ≤ b i)
    (hw : ∀ i ∈ s, v (w i) ≤ 1) (h0 : ∑ i ∈ s, w i = 0)
    (ha : slope s b w ≠ 0) (hk : 0 < k) (hr : 0 < ρ) (hr' : ρ < 1)
    (hsmall : v (slope s a w) <
      (v (slope s b w)^2)^(k-1) * v (jet s (fun i => (shifted a m i:ℤ)) w k) *
        v (k.factorial:K) * ρ^(k-1)) :
    ∃ z u, CriticalPair v s a b w z u ρ := by
  let d := shifted a m
  let e := shifted b n
  let A := slope s b w
  have hb : v A ≤ 1 := by
    unfold A; rw [← sum_shifted hn h0]; exact bounded_slope hv hw e
  have hf : Normal v (scaled s d e w A) := normal_scaled hv d hw h0 (sum_shifted hn h0) ha
  have hh : v (((dx (scaled s d e w A)).coeff 0).coeff 0) <
      v (((scaled s d e w A).coeff 0).coeff k) * v (k.factorial:K) * ρ^(k-1) := by
    rw [scaled_dx s d e w ha,scaled_x s d e w ha hk,map_mul,map_pow,map_pow,sum_shifted hm h0]
    exact hsmall
  have hp : 0 < v (((scaled s d e w A).coeff 0).coeff k) := by
    by_contra! h
    exact hh.not_ge (le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (v.nonneg _)) (pow_nonneg hr.le _)) (v.nonneg _))
  obtain ⟨x,y,hx,hy,hf',hd,hu⟩ := critical_in_disc hv hf hp le_rfl hr hr' hh
  let z := 1+A^2*x
  let u := 1+A*y
  have hz : v (z-1) ≤ ρ := by
    rw [show z-1 = A^2*x by unfold z;ring,map_mul,map_pow]
    exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) hb)).trans hx
  have hu' : v (u-1) ≤ v A * ρ := by
    rw [show u-1 = A*y by unfold u;ring,map_mul]
    exact mul_le_mul_of_nonneg_left hy (v.nonneg _)
  have hz1 := unit_of_near hv (hz.trans_lt hr')
  have hu1 := unit_of_near hv (hu'.trans_lt
    ((mul_le_of_le_one_left hr.le hb).trans_lt hr'))
  have hzn : z ≠ 0 := fun h => zero_ne_one (by simpa only [h,map_zero] using hz1)
  have hun : u ≠ 0 := fun h => zero_ne_one (by simpa only [h,map_zero] using hu1)
  have he : ∑ i ∈ s, moved d e w z u i = 0 := by
    rw [show ∑ i ∈ s, moved d e w z u i = _ from (scaled_value s d e w ha x y).symm,
      hf',mul_zero]
  refine ⟨z,u,hz,hu',hz1,hu1,?_,?_,?_⟩
  · rw [sum_congr rfl (fun _ hi => moved_weight (w := w) hm hn hzn hun hi),← mul_sum,he,mul_zero]
  · rw [slope_shifted hm hn hzn hun,← sum_shifted hm he]
    have h := scaled_horizontal s d e w ha x y
    rw [hd,mul_zero] at h
    exact mul_eq_zero_of_right _ h.symm
  · rw [slope_shifted hm hn hzn hun,← sum_shifted hn he,map_mul,map_mul,map_zpow₀,
      map_zpow₀,hz1,hu1,one_zpow,one_zpow,one_mul,one_mul]
    have h := congrArg v (scaled_vertical s d e w ha x y)
    rw [map_mul,map_mul,hu,hu1,mul_one,mul_one] at h
    exact h.symm

end Schinzel.FiniteContact
