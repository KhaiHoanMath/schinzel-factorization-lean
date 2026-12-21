module

public import Schinzel.GaussLine
public import Schinzel.Normal
public import Schinzel.OneVariable
public import Schinzel.OnePlace

@[expose] public section

/-!
# Coefficient height along power lines

A Laurent associate of an ordinary polynomial differs from it by a
translation and a nonzero scalar. The product formula removes the scalar.
The remaining coefficients are subset sums of the coefficients on the
original support. This gives a uniform bound even on exceptional lines
where some exponents coincide.
-/

namespace Schinzel
open Polynomial NumberField Real
open scoped nonZeroDivisors

variable {K : Type*} [Field K] {n : ℕ} {J : Laurent K n} {a : Vec n}
    {f : K[X]}

private theorem spec_associated_coeff (ha : Associated (spec a J) f.toLaurent) :
    ∃ c : K, c ≠ 0 ∧ ∃ z : ℤ, ∀ i : ℕ, (spec a J).coeff (i + z) = c * f.coeff i := by
  obtain ⟨u, hu⟩ := ha.symm
  obtain ⟨v, c, hc, he⟩ := unit_single (u.isUnit.map (RankOne.collapse (K := K)).symm)
  apply_fun RankOne.collapse at he
  rw [RingEquiv.apply_symm_apply, RankOne.collapse,
    AddMonoidAlgebra.mapDomainRingEquiv_single] at he
  obtain ⟨z, hz⟩ : ∃ z : ℤ, u.val = AddMonoidAlgebra.single z c := ⟨_, he⟩
  refine ⟨c, hc, z, fun i => ?_⟩
  rw [← hu, hz, AddMonoidAlgebra.coeff_mul_single_add, mul_comm,
    LaurentPolynomial.coeff_toLaurent]
  exact congrArg (c * ·)
    (Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding (R := ℤ)).injective _ i)

theorem spec_associated_support_card (ha : Associated (spec a J) f.toLaurent) :
    f.support.card ≤ J.coeff.support.card := by
  obtain ⟨c, hc, z, hz⟩ := spec_associated_coeff ha
  refine le_trans ?_ (Finset.card_image_le (s := J.coeff.support) (f := line a))
  refine Finset.card_le_card_of_injOn (fun i : ℕ => (i : ℤ) + z) ?_ ?_
  · intro i hi
    have hm : (i : ℤ) + z ∈ (spec a J).coeff.support :=
      Finsupp.mem_support_iff.mpr ((hz i).trans_ne (mul_ne_zero hc (mem_support_iff.mp hi)))
    exact Finsupp.mapDomain_support hm
  · intro i _ j _ he
    exact Nat.cast_injective (add_right_cancel he)

variable [NumberField K]

/-- An integral scalar multiple at the finite places suffices. Its
archimedean sums need only be bounded, with no monicity requirement. -/
theorem coefficientHeight_le_of_scaled {c : K} (hf : f ≠ 0) (hc : c ≠ 0)
    (hfin : ∀ (v : FinitePlace K) (i : ℕ), v (c * f.coeff i) ≤ 1)
    (R : InfinitePlace K → ℝ) (harch : ∀ w, w c * archSum f w ≤ R w) :
    coefficientHeight f ≤
      (∑ w : InfinitePlace K, (w.mult : ℝ) * log (R w)) / Module.finrank ℚ K := by
  classical
  have h₁ := gauss_log_support hf
  have h₂ := FinitePlace.hasFiniteMulSupport hc
  let S := h₁.toFinset ∪ h₂.toFinset
  have hs₁ : h₁.toFinset ⊆ S := Finset.subset_union_left
  have hs₂ : h₂.toFinset ⊆ S := Finset.subset_union_right
  have hfinite := Finset.sum_le_sum (s := S) (f := fun v => log (v c) + log (gauss v f))
      (g := fun _ => (0:ℝ)) (by
    intro v _
    obtain ⟨i, hi⟩ := exists_eq_gauss v f
    rw [← log_mul (show v c ≠ 0 from (v.val.pos hc).ne') (gauss_pos v hf).ne']
    apply log_nonpos (mul_pos (show 0 < v c from v.val.pos hc) (gauss_pos v hf)).le
    rw [hi, ← map_mul]
    exact hfin v i)
  rw [Finset.sum_add_distrib, Finset.sum_const_zero] at hfinite
  have hinf :
      ∑ w : InfinitePlace K, ((w.mult : ℝ) * log (w c) + w.mult * log (archSum f w)) ≤
        ∑ w : InfinitePlace K, (w.mult : ℝ) * log (R w) := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_add, ← log_mul (show w c ≠ 0 from (w.val.pos hc).ne') (archSum_pos hf w).ne']
    exact mul_le_mul_of_nonneg_left
      (log_le_log (mul_pos (w.val.pos hc) (archSum_pos hf w)) (harch w)) (by positivity)
  rw [Finset.sum_add_distrib] at hinf
  unfold coefficientHeight
  rw [finsum_eq_sum_of_support_toFinset_subset _ h₁ hs₁]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold archSum at hinf
  linarith only [hfinite, hinf, determinant_product_formula hc S hs₂]

/-- The constant is uniform over every direction and every nonzero
ordinary representative. Distinct exponents may project to the same
integer. -/
theorem spec_coefficientHeight_bound (J : Laurent K n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Vec n) (f : K[X]), Associated (spec a J) f.toLaurent →
      f ≠ 0 → coefficientHeight f ≤ C := by
  classical
  obtain ⟨s, hs⟩ := spec_coeff_finite J
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ s (fun x => x)
  let m := algebraMap (𝓞 K) K b.val
  have hm : m ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero b.property)
  have hint (x : K) (hx : x ∈ s) (v : FinitePlace K) : v (m*x) ≤ 1 := by
    rw [show m*x = b.val • x from (Algebra.smul_def _ _).symm]
    exact finitePlace_le_one_iff.mpr (hb x hx) v
  let R (w : InfinitePlace K) := J.coeff.support.card * ∑ x ∈ s, w (m*x)
  let C := (∑ w : InfinitePlace K, (w.mult : ℝ) * log (R w)) / Module.finrank ℚ K
  refine ⟨max 0 C, le_max_left _ _, fun a f ha hf => le_trans ?_ (le_max_right _ _)⟩
  obtain ⟨c, hc, z, hz⟩ := spec_associated_coeff ha
  have hmem (i : ℕ) : c * f.coeff i ∈ s := by rw [← hz]; exact hs _ _
  apply coefficientHeight_le_of_scaled hf (mul_ne_zero hm hc) _ R
  · intro w
    rw [archSum, Finset.mul_sum]
    have hs₀ : 0 ≤ ∑ x ∈ s, w (m*x) := Finset.sum_nonneg fun _ _ => w.val.nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (spec_associated_support_card ha)) hs₀)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← map_mul, mul_assoc]
    exact Finset.single_le_sum (f := fun x => w (m*x)) (fun _ _ => w.val.nonneg _) (hmem i)
  · intro v i
    rw [mul_assoc]
    exact hint _ (hmem i) v

/-- In particular the required height bound holds off the collision
hyperplanes. -/
theorem binary_spec_height (J : Laurent K n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n, Generic (collisionSet J) a → ∀ f : K[X],
      Associated (spec a J) f.toLaurent → f ≠ 0 → coefficientHeight f ≤ C := by
  obtain ⟨C, hc, h⟩ := spec_coefficientHeight_bound J
  exact ⟨C, hc, fun a _ => h a⟩

end Schinzel
