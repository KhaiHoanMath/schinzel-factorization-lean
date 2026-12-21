module

public import Schinzel.WittAbsoluteHeight

/-!
# Summing the excess over critical values

With a separate number field for each point, we apply the asymmetric
inequality to the character defining its critical value. Only the ordinary
height costs a factor equal to the size of the exponent vector. The radical
and the root discriminant are charged to the original point.
-/

@[expose] public section

namespace Schinzel.Witt.LineAtlas

noncomputable section

open ArithmeticPlaces NumberField Real

variable {K : Type} [Field K] [NumberField K] {ι : Type*}

private theorem height_nonneg (x : K) : 0 ≤ height x :=
  div_nonneg (Height.zero_le_logHeight₁ x) degree_pos.le

/-- Unlike the radical, the height of a character grows with the exponents. -/
theorem height_monomial (t : Finset ι) (x : ι → K) (a : ι → ℤ)
    {V : ℝ} (hv : ∀ i ∈ t, (a i).natAbs ≤ V) :
    height (∏ i ∈ t, x i ^ a i) ≤ V * ∑ i ∈ t, height (x i) := by
  rw [Finset.mul_sum]
  unfold height
  refine (div_le_div_of_nonneg_right
    (Height.logHeight₁_prod_le t (fun i ↦ x i ^ a i)) degree_pos.le).trans ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  rw [Height.logHeight₁_zpow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hv i hi) (height_nonneg _)

/-- The excess at one critical value. The value 1 contributes zero
by the conventions for height and order at zero. -/
theorem critical_excess (h : AffineVanishing K)
    (t : Finset ι) (x : ι → K) (a : ι → ℤ) (hx : ∀ i ∈ t, x i ≠ 0)
    {R : ℕ} (hr : 4 ≤ R) {V D : ℝ} (hV : 0 ≤ V) (hv : ∀ i ∈ t, (a i).natAbs ≤ V)
    (hd : 1 + log (degree K) ≤ D) :
    let y := ∏ i ∈ t, x i ^ a i
    height (y-1) - numeratorRadical (y-1) ≤ (40+18*(6*(16+denominatorConstant))) *
      ((V/R + 2*(R:ℝ)^3) * (∑ i ∈ t, height (x i)) +
        (R:ℝ)^(32^18 : ℕ)*(D^(32^18 : ℕ) + logRootDiscr K)) := by
  intro y
  have hc : 0 ≤ 40+18*(6*(16+denominatorConstant)) := by
    linarith only [one_le_denominatorConstant]
  have hD : 0 ≤ 1 + log (degree K) := add_nonneg zero_le_one (log_nonneg one_le_degree)
  by_cases hy : y-1 = 0
  · rw [hy]
    have hn : numeratorRadical (0:K) = 0 := by simp [numeratorRadical, primeOrder]
    have hs := Finset.sum_nonneg (s := t) (fun i _ ↦ height_nonneg (x i))
    have hd' := hD.trans hd
    have hδ := logRootDiscr_nonneg (K := K)
    have hz : height (0 : K) = 0 := by simp [height]
    rw [hz, hn, sub_zero]
    positivity
  have hn : y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero (a i) (hx i hi)
  apply (asymmetric_height_prime_sums h hn hy hr).trans
  apply mul_le_mul_of_nonneg_left _ hc
  apply add_le_add
  · rw [add_mul, div_mul_eq_mul_div, mul_assoc 2, mul_left_comm 2]
    exact add_le_add (div_le_div_of_nonneg_right (height_monomial t x a hv) (by positivity))
      (mul_le_mul_of_nonneg_left (divisorRadical_prod_zpow_le_height t hx a) (by positivity))
  · exact mul_le_mul_of_nonneg_left
      (add_le_add_left (pow_le_pow_left₀ hD hd _) _) (by positivity)

/-- For the set of critical points, `B` bounds the sum of the coordinate
heights and root discriminants, `V` bounds the character exponents, and
`D` bounds one plus the logarithm of each residue field degree. Conjugate
points may occur as distinct indices. -/
theorem sum_critical_excess {α : Type*} (s : Finset α) (t : Finset ι)
    (F : α → Type) [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (x : ∀ r, ι → F r) (a : ι → ℤ)
    (hyp : ∀ r ∈ s, AffineVanishing (F r))
    (hx : ∀ r ∈ s, ∀ i ∈ t, x r i ≠ 0)
    {R : ℕ} (hr : 4 ≤ R) {V B D : ℝ} (hV : 0 ≤ V) (hv : ∀ i ∈ t, (a i).natAbs ≤ V)
    (hd : ∀ r ∈ s, 1 + log (degree (F r)) ≤ D)
    (hb : ∑ r ∈ s, ((∑ i ∈ t, height (x r i)) + logRootDiscr (F r)) ≤ B) :
    let y (r : α) := ∏ i ∈ t, x r i ^ a i
    (∑ r ∈ s, (height (y r - 1) - numeratorRadical (y r - 1))) ≤
      (40+18*(6*(16+denominatorConstant))) *
      ((V/R + 2*(R:ℝ)^3) * B + (R:ℝ)^(32^18 : ℕ)*(s.card*D^(32^18 : ℕ) + B)) := by
  intro y
  have hc : 0 ≤ 40+18*(6*(16+denominatorConstant)) := by
    linarith only [one_le_denominatorConstant]
  rw [Finset.sum_add_distrib] at hb
  have h₁ := Finset.sum_nonneg (s := s) fun r _ ↦ Finset.sum_nonneg
    (s := t) (fun i _ ↦ height_nonneg (x r i))
  have h₂ := Finset.sum_nonneg (s := s) fun r _ ↦ logRootDiscr_nonneg (K := F r)
  refine (Finset.sum_le_sum (fun r hr' ↦
    critical_excess (hyp r hr') t (x r) a (hx r hr') hr hV hv (hd r hr'))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  exact add_le_add (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right h₂).trans hb) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add_right ((le_add_of_nonneg_left h₁).trans hb) _)
      (by positivity))

/-- The numerical step at the critical values. For a scale `L ≥ 1`,
one can take `R = ⌈L⁶⌉`. Here `M` bounds the number of points,
`M L` bounds the sum of heights and root discriminants, and `V M`
is the scale of the line. The exponent `k` is left variable. -/
theorem critical_loss {k : ℕ} (hk : 3 ≤ k) {R V M L B D m : ℝ}
    (hL : 1 ≤ L) (hR : L^6 ≤ R) (hR' : R ≤ (2*L)^6)
    (hV : 0 ≤ V) (hm : 0 ≤ m) (hm' : m ≤ M) (hB : B ≤ M*L)
    (hD : 0 ≤ D) (hD' : D ≤ 2*L) :
    (V/R + 2*R^3) * B + R^k*(m*D^k+B) ≤
      V*M / L^5 + 4*M*(2*L)^(7*k+1) := by
  have hM := hm.trans hm'
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < R := (pow_pos hl _).trans_le hR
  have hl' : L ≤ 2*L := by linarith
  have hl₂ := hL.trans hl'
  have hLk : L ≤ (2*L)^k := hl'.trans (le_self_pow₀ hl₂ (by omega))
  have h₁ : V/R * B ≤ V*M / L^5 := by
    calc
      _ ≤ V/R * (M*L) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ V/L^6 * (M*L) := by gcongr
      _ = V*M / L^5 := by field_simp
  have h₂ : 2*R^3 * B ≤ 2*M*(2*L)^(7*k+1) := by
    have hpow : ((2*L)^6)^3 ≤ (2*L)^(7*k) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hl₂ (by omega)
    calc
      _ ≤ 2*R^3 * (M*L) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ 2*(2*L)^(7*k) * (M*(2*L)) := by
        have he := (pow_le_pow_left₀ hr.le hR' 3).trans hpow
        exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
          (mul_le_mul_of_nonneg_left hl' hM) (by positivity) (by positivity)
      _ = 2*M*(2*L)^(7*k+1) := by rw [pow_succ]; ring
  have h₃ : R^k*(m*D^k+B) ≤ 2*M*(2*L)^(7*k+1) := by
    have hmk : m*D^k+B ≤ M*(2*L)^k + M*(2*L)^k :=
      add_le_add (mul_le_mul hm' (pow_le_pow_left₀ hD hD' _) (by positivity) hM)
        (hB.trans (mul_le_mul_of_nonneg_left hLk hM))
    calc
      _ ≤ R^k * (M*(2*L)^k+M*(2*L)^k) := mul_le_mul_of_nonneg_left hmk (by positivity)
      _ ≤ ((2*L)^6)^k * (M*(2*L)^k+M*(2*L)^k) := by gcongr
      _ = 2*M*(2*L)^(7*k) := by
        rw [← pow_mul, show 7*k = 6*k+k by omega, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl₂ (by omega)) (by positivity)
  rw [add_mul, add_assoc]
  refine add_le_add h₁ ((add_le_add h₂ h₃).trans_eq ?_)
  ring

/-- The bound for one family of critical points with parameter `⌈L⁶⌉`.
Here `L` represents the logarithm of the line length. The estimates for
point counts, heights and discriminants are separate geometric inputs. -/
theorem critical_loss_bound {α : Type*} (s : Finset α) (t : Finset ι)
    (F : α → Type) [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (x : ∀ r, ι → F r) (a : ι → ℤ)
    (q : ∀ r, RangePredicate (F r))
    (range_top : ∀ r ∈ s, RangeTop (q r)) (affine_lt : ∀ r ∈ s, AffineTheorem (q r))
    (hx : ∀ r ∈ s, ∀ i ∈ t, x r i ≠ 0)
    {V M L : ℝ} (hL : 2 ≤ L) (hV : 0 ≤ V) (hv : ∀ i ∈ t, (a i).natAbs ≤ V)
    (hd : ∀ r ∈ s, 1 + log (degree (F r)) ≤ 2*L) (hm : s.card ≤ M)
    (hb : ∑ r ∈ s, ((∑ i ∈ t, height (x r i)) + logRootDiscr (F r)) ≤ M*L) :
    let y (r : α) := ∏ i ∈ t, x r i ^ a i
    (∑ r ∈ s, (height (y r - 1) - numeratorRadical (y r - 1))) ≤
      (40+18*(6*(16+denominatorConstant))) *
        (V*M/L^5 + 4*M*(2*L)^(7*(32^18 : ℕ)+1)) := by
  intro y
  let R := ⌈L^6⌉₊
  have hR : L^6 ≤ (R:ℝ) := Nat.le_ceil _
  have hl : (2:ℝ)^6 ≤ L^6 := pow_le_pow_left₀ (by norm_num) hL _
  have hr : 4 ≤ R := by
    have h4 : (4:ℝ) ≤ R := (show (4:ℝ) ≤ 2^6 by norm_num).trans (hl.trans hR)
    exact_mod_cast h4
  have hR' : (R:ℝ) ≤ (2*L)^6 := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ L^6 by positivity)).le.trans
    rw [mul_pow]
    linarith only [hl]
  have hc : 0 ≤ 40+18*(6*(16+denominatorConstant)) := by
    linarith only [one_le_denominatorConstant]
  have h : ∀ r ∈ s, AffineVanishing (F r) := fun r hr ↦
    affine_of_range_and_vanishing (q r) (range_top r hr) (affine_lt r hr)
  exact (sum_critical_excess s t F x a h hx hr hV hv hd hb).trans
    (mul_le_mul_of_nonneg_left
      (critical_loss (by decide : 3 ≤ (32^18:ℕ)) (by linarith only [hL]) hR hR' hV
        (by positivity) hm le_rfl (by positivity) le_rfl) hc)

end
end Schinzel.Witt.LineAtlas
