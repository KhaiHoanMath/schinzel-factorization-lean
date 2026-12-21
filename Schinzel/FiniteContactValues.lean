module

public import Schinzel.FiniteContactGroup
public import Schinzel.Laurent

@[expose] public section

/-!
# The two bounds for a group of assigned roots

If S ≠ 1, the entire group is charged one copy of the positive
valuation of the transverse derivative and one copy of the valuation
of S − 1. If S = 1, one copy of the first nonzero moment suffices.
In both cases the other cost depends only on monomial sizes.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Finset FiniteJet Real

variable {K ι κ : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {s : Finset ι} {a b : ι → ℤ} {c : ι → K} {t u : K} {B : ℝ}

include hv

theorem grouped_away (hs : s.Nonempty) (ht : t ≠ 0) (hu : u ≠ 1) (hu' : v (u-1) < 1)
    (hB : 0 < B) (hw : ∀ i ∈ s, v (c i * t ^ a i) ≤ B)
    (h0 : ∑ i ∈ s, weight a b c t u i = 0)
    (hsmall : B * v (u-1) < v (transverse s a b c t u))
    (S : Finset κ) {x : κ → K} (hinj : Set.InjOn x S)
    (hr : ∀ i ∈ S, ∑ l ∈ s, c l * x i ^ a l = 0)
    (hnear : ∀ i ∈ S, v (x i / t - 1) < 1) :
    ∑ i ∈ S, -log (v (t / x i - 1)) ≤ log B +
      max 0 (-log (v (transverse s a b c t u))) - log (v (u-1)) := by
  obtain ⟨l,_,hm⟩ := exists_min_image s a hs
  have hw' (i : ι) (hi : i ∈ s) : v (weight a b c t u i) ≤ B := by
    rw [weight,map_mul,map_zpow₀,unit_of_near hv hu',one_zpow,mul_one]
    exact hw i hi
  have hc := centre_value hv hm ht hu' hB.le hw' h0 hsmall
  have hA := (mul_nonneg hB.le (v.nonneg _)).trans_lt hsmall
  have hd := v.pos (sub_ne_zero.mpr hu)
  have hne : (slice s a c (a l)).eval t ≠ 0 := by
    intro h
    rw [h,mul_zero,map_zero] at hc
    exact (mul_pos hA hd).ne hc
  have hn (i : κ) (hi : i ∈ S) : x i ≠ t := by
    intro e
    exact hne (root_slice hm ht (e ▸ hr i hi))
  have hcoeff : (translated (slice s a c (a l)) t).coeff 0 = (slice s a c (a l)).eval t := by
    simp [translated,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp]
  have hg := grouped hv hm ht hB hw S hinj hr hnear hn (j := 0) (by omega)
    (hcoeff.trans_ne hne)
  rw [hcoeff,hc,Real.log_mul hA.ne' hd.ne'] at hg
  linarith only [hg,le_max_right 0 (-log (v (transverse s a b c t u)))]

theorem grouped_at_one (hs : s.Nonempty) (ht : t ≠ 0)
    (hB : 0 < B) (hw : ∀ i ∈ s, v (c i * t ^ a i) ≤ B)
    {j : ℕ} (horder : ∀ k < j, jet s a (fun i => c i * t ^ a i) k = 0)
    (hlead : jet s a (fun i => c i * t ^ a i) j ≠ 0)
    (S : Finset κ) {x : κ → K} (hinj : Set.InjOn x S)
    (hr : ∀ i ∈ S, ∑ l ∈ s, c l * x i ^ a l = 0)
    (hnear : ∀ i ∈ S, v (x i / t - 1) < 1) (hnz : ∀ i ∈ S, x i ≠ t) :
    ∑ i ∈ S, -log (v (t / x i - 1)) ≤ log B +
      max 0 (-log (v (jet s a (fun i => c i * t ^ a i) j))) := by
  obtain ⟨l,_,hm⟩ := exists_min_image s a hs
  have he (k : ℕ) (hk : k ≤ j) :
      t ^ a l * (translated (slice s a c (a l)) t).coeff k =
        jet s a (fun i => c i * t ^ a i) k := by
    rw [coeff_slice hm ht, jet_shift_of_vanishing (fun w h => horder w (h.trans_le hk))]
  have hlo (k : ℕ) (hk : k < j) : (translated (slice s a c (a l)) t).coeff k = 0 :=
    (mul_eq_zero.mp ((he k hk.le).trans (horder k hk))).resolve_left (zpow_ne_zero _ ht)
  have hj := right_ne_zero_of_mul ((he j le_rfl).trans_ne hlead)
  have hg := grouped hv hm ht hB hw S hinj hr hnear hnz hlo hj
  rw [he j le_rfl, sub_eq_add_neg] at hg
  exact hg.trans (add_le_add_right (le_max_right _ _) _)

omit hv
variable {n : ℕ}

/-- The local sum of coordinate sizes in (mv:budget). -/
def coordinateCost (v : AbsoluteValue K ℝ) (a b : Vec n) (t u : K) : ℝ :=
  ∑ j, |log (v (t ^ a j * u ^ b j))|

/-- The factor B in the preceding bounds can be taken to be
exp(D times the sum of coordinate sizes), where D bounds each
coordinate of each original exponent. -/
theorem monomial_bound (v : AbsoluteValue K ℝ) (a b : Vec n) {t u c : K}
    (ht : t ≠ 0) (hu : v u = 1) (hc : v c ≤ 1) {D : ℝ}
    {i : Vec n} (hi : ∀ j, |(i j:ℝ)| ≤ D) :
    v (c * t ^ line a i) ≤ exp (D * coordinateCost v a b t u) := by
  rw [map_mul]
  apply (mul_le_of_le_one_left (v.nonneg _) hc).trans
  rw [← Real.log_le_iff_le_exp (v.pos (zpow_ne_zero _ ht)),map_zpow₀,Real.log_zpow]
  change ((∑ j, i j * a j : ℤ):ℝ) * log (v t) ≤ _
  rw [Int.cast_sum,sum_mul,coordinateCost,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [map_mul,map_zpow₀,map_zpow₀,hu,one_zpow,mul_one,Real.log_zpow,Int.cast_mul,mul_assoc]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hi j) (abs_nonneg _))

end Schinzel.FiniteContact
