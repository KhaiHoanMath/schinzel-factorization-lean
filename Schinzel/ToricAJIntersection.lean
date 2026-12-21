module

public import Schinzel.ToricAJAxes
public import Schinzel.IntermediateFirstSlope

@[expose] public section

/-!
# Testing a normal crossing along the two axes

For a monomial divisor, the first expansion tests one exponent and
the second tests the other. The coefficient field of each expansion
contains the original coefficient ring faithfully, so both tests
together are equivalent to divisibility in the two-variable ring.
-/

namespace Schinzel.Toric.Axes
open MvPowerSeries
variable {L : Type*} [Field L]

theorem crossing_ne_zero {f : Germ L} (h : NormalCrossings f) : f ≠ 0 := by
  obtain ⟨n,u,hu,rfl⟩ := h
  apply mul_ne_zero _ hu.ne_zero
  intro he
  have hc := coeff_monomial_same n (1 : L)
  rw [he,map_zero] at hc
  exact zero_ne_one hc

private theorem axis_bound (e : Germ L ≃+* Iter L) (s : Option Unit)
    (index : ℕ → ℕ → (Option Unit →₀ ℕ))
    (hs : ∀ i j, index i j s = j)
    (hc : ∀ f : Germ L, ∀ i j, PowerSeries.coeff i (PowerSeries.coeff j (e f)) =
      coeff (index i j) f)
    {n : Option Unit →₀ ℕ} {x : Germ L}
    (hd : along e (monomial n 1) ∣ along e x)
    {i j : ℕ} (hx : coeff (index i j) x ≠ 0) : n s ≤ j := by
  have hm : (PowerSeries.X : Local L) ^ n s ∣ along e (monomial n 1) := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    have he : PowerSeries.coeff k (e (monomial n 1)) = 0 := by
      ext l
      have hn : index l k ≠ n := fun h => hk.ne ((hs l k).symm.trans (DFunLike.congr_fun h s))
      rw [hc,coeff_monomial,ite_eq_right hn,map_zero]
    change PowerSeries.coeff k (PowerSeries.map (ι L) (e (monomial n 1))) = _
    rw [PowerSeries.coeff_map,he,map_zero]
  by_contra! h
  have hv := PowerSeries.X_pow_dvd_iff.mp (hm.trans hd) j h
  change PowerSeries.coeff j (PowerSeries.map (ι L) (e x)) = _ at hv
  have hi : Function.Injective (ι L) := IsFractionRing.injective _ (FractionRing (PowerSeries L))
  rw [PowerSeries.coeff_map,map_eq_zero_iff _ hi] at hv
  exact hx (by rw [← hc,hv,map_zero])

theorem intersection {f : Germ L} (h : NormalCrossings f) (j : ℕ) (x : Germ L)
    (h₁ : along (first L) f ^ j ∣ along (first L) x)
    (h₂ : along (second L) f ^ j ∣ along (second L) x) : f ^ j ∣ x := by
  obtain ⟨n,u,hu,rfl⟩ := h
  have d (e : Germ L ≃+* Iter L)
      (h : along e (monomial n 1 * u) ^ j ∣ along e x) :
      along e (monomial (j • n) 1) ∣ along e x := by
    rw [← map_pow,mul_pow,monomial_pow,one_pow,map_mul] at h
    exact dvd_trans (dvd_mul_right _ _) h
  have he (a : Option Unit →₀ ℕ) (ha : coeff a x ≠ 0) : j • n ≤ 1 • a := by
    rw [one_smul]
    have hx : coeff (seriesIndex (a (some ())) (a none)) x ≠ 0 := by
      rwa [seriesIndex_eq]
    intro t
    cases t with
    | none => exact axis_bound _ none seriesIndex (by simp [seriesIndex]) first_coeff (d _ h₁) hx
    | some y =>
      cases y
      exact axis_bound _ (some ()) (fun i k => seriesIndex k i)
        (by simp [seriesIndex]) second_coeff (d _ h₂) hx
  obtain ⟨g,hg,_⟩ := divide_expanded one_ne_zero he
  rw [expand_one_apply] at hg
  rw [mul_pow,hg]
  exact ((associated_mul_unit_left _ _ (hu.pow _)).dvd).trans (dvd_mul_left _ _)

end Schinzel.Toric.Axes
