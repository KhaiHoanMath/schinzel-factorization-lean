module

public import Schinzel.Flip
public import Schinzel.FiniteGauss
public import Schinzel.IntegralPlaces
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public section

/-!
# The partial reciprocal over a totally real field

Multiplicativity of the nonarchimedean Gauss norm controls all finite
places at once. At the real places, the constant coefficient is the
sum of squares. The product formula then makes each nonzero coefficient
cost at least one in the sum over the real places, after a common
denominator is cleared.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial NumberField
open scoped Polynomial nonZeroDivisors
namespace RealFlip
variable {K : Type*} [Field K] [NumberField K]


def HasMax (v : FinitePlace K) (P : LaurentPolynomial K) (B : ℝ) : Prop :=
  (∀ i, v (P.coeff i) ≤ B) ∧ ∃ i, v (P.coeff i) = B

variable {v : FinitePlace K} {P Q : LaurentPolynomial K} {B C : ℝ}

theorem HasMax.unique (h : HasMax v P B) (g : HasMax v P C) : B = C := by
  obtain ⟨i, hi⟩ := h.2
  obtain ⟨j, hj⟩ := g.2
  exact le_antisymm (hi.symm.trans_le (g.1 _)) (hj.symm.trans_le (h.1 _))

theorem shifted_max (v : FinitePlace K) (f : K[X]) (z : ℤ) :
    HasMax v (f.toLaurent * T z) (gauss v f) := by
  have h (i : ℤ) :
      (f.toLaurent * T z).coeff i = f.toLaurent.coeff (i + -z) := by
    rw [T, coeff_mul_single_apply, mul_one]
  have he (i : ℕ) : f.toLaurent.coeff (i : ℤ) = f.coeff i := by
    rw [coeff_toLaurent]
    exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _
  constructor
  · intro i
    rw [h]
    by_cases hm : i + -z ∈ f.toLaurent.coeff.support
    · rw [support_coeff_toLaurent] at hm
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm
      rw [← hj, Nat.castEmbedding_apply, he]
      exact le_gauss _ _ _
    · rw [Finsupp.notMem_support_iff.mp hm, map_zero]
      exact gauss_nonneg _ _
  · obtain ⟨i, hi⟩ := exists_eq_gauss v f
    exact ⟨i+z, by rw [h, add_neg_cancel_right, he, hi]⟩

omit [NumberField K] in
theorem shifted_rep (P : LaurentPolynomial K) :
    ∃ (f : K[X]) (z : ℤ), P = f.toLaurent * T z := by
  by_cases h : P = 0
  · exact ⟨0, 0, by simp [h]⟩
  obtain ⟨f, z, -, hf⟩ := exists_ordinary_shift h
  exact ⟨f, z, hf⟩

theorem exists_max (v : FinitePlace K) (P : LaurentPolynomial K) : ∃ B, HasMax v P B := by
  obtain ⟨f, z, rfl⟩ := shifted_rep P
  exact ⟨_, shifted_max v f z⟩

theorem HasMax.mul (h : HasMax v P B) (g : HasMax v Q C) :
    HasMax v (P * Q) (B * C) := by
  obtain ⟨f, z, rfl⟩ := shifted_rep P
  obtain ⟨q, y, rfl⟩ := shifted_rep Q
  rw [h.unique (shifted_max v f z), g.unique (shifted_max v q y),
    ← gauss_mul, mul_mul_mul_comm, ← map_mul, ← mul_assoc, mul_T_assoc]
  exact shifted_max _ _ _

theorem HasMax.inv (h : HasMax v P B) : HasMax v (invert P) B := by
  obtain ⟨i, hi⟩ := h.2
  exact ⟨fun j => by rw [invert_apply]; exact h.1 _, -i, by rw [invert_apply, neg_neg, hi]⟩

theorem flip_finitePlace (he : P * invert P = Q * invert Q) (hq : ∀ i, v (Q.coeff i) ≤ 1) :
    ∀ i, v (P.coeff i) ≤ 1 := by
  obtain ⟨B, hb⟩ := exists_max v P
  obtain ⟨C, hc⟩ := exists_max v Q
  have h := hb.mul hb.inv
  rw [he] at h
  have heq := h.unique (hc.mul hc.inv)
  obtain ⟨i, hi⟩ := hc.2
  have h1 : C ≤ 1 := hi.symm.trans_le (hq i)
  have h0 : 0 ≤ C := hi ▸ v.val.nonneg _
  exact fun j => (hb.1 j).trans (by nlinarith)


theorem arch_cost {x : K} (hx : x ≠ 0) (hf : ∀ v : FinitePlace K, v x ≤ 1) :
    1 ≤ ∑ w : InfinitePlace K, (w x)^2 := by
  classical
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  by_contra! hlt
  have h (v : InfinitePlace K) : v x ^ v.mult < 1 := by
    have hv := (Finset.single_le_sum (s := Finset.univ) (f := fun y : InfinitePlace K => y x ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ v)).trans_lt hlt
    exact pow_lt_one₀ (a := v x) (v.val.nonneg x) (by nlinarith) InfinitePlace.mult_pos.ne'
  have h₁ : (∏ v : InfinitePlace K, v x ^ v.mult) < 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    refine lt_of_le_of_lt (mul_le_of_le_one_right
      (pow_nonneg (w.val.nonneg _) _) ?_) (h w)
    exact Finset.prod_le_one₀ (fun v _ => pow_nonneg (v.val.nonneg _) _) (fun v _ => (h v).le)
  have h₂ : (∏ᶠ v : FinitePlace K, v x) ≤ 1 := by
    have ha : (Function.mulSupport fun v : FinitePlace K => v x).Finite :=
      FinitePlace.hasFiniteMulSupport hx
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := ha.toFinset)
      (fun _ hi => ha.mem_toFinset.mpr hi)]
    exact Finset.prod_le_one₀ (fun v _ => v.val.nonneg _) (fun v _ => hf v)
  exact h₁.not_ge ((prod_abs_eq_one hx).symm.trans_le
    (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (v.val.nonneg _) _) h₂))

variable {n : ℕ} {a : Vec n} {F : Laurent K n}

theorem denominator (F : Laurent K n) : ∃ d : K, d ≠ 0 ∧
    ∀ v : FinitePlace K, ∀ u ∈ F.coeff.support, v (d * F.coeff u) ≤ 1 := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ F.coeff.support F.coeff
  refine ⟨algebraMap (𝓞 K) K b.val, RingOfIntegers.coe_ne_zero_iff.mpr
    (nonZeroDivisors.ne_zero b.property), fun v u hu => ?_⟩
  rw [← Algebra.smul_def]
  exact finitePlace_le_one_iff.mpr (hb u hu) v

omit [NumberField K] in
theorem spec_coeff (ha : Generic (collisionSet F) a) {u : Vec n}
    (hu : u ∈ F.coeff.support) : (spec a F).coeff (line a u) = F.coeff u := by
  change (F.coeff.mapDomain (line a)) (line a u) = _
  rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_eq_single_of_mem u hu, Finsupp.single_eq_same]
  intro w hw hne
  exact Finsupp.single_eq_of_ne (fun h => hne (support_separated F ha hw hu h.symm))

omit [NumberField K] in
theorem flip_scaled (he : P * invert P = Q * invert Q) (d : K) :
    (d • P) * invert (d • P) = (d • Q) * invert (d • Q) := by
  rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, he]


omit [NumberField K] in
theorem squares (P : LaurentPolynomial K) :
    (P * invert P).coeff 0 = ∑ i ∈ P.coeff.support, P.coeff i ^ 2 := by
  simp only [coeff_mul_apply_left, Finsupp.sum, add_zero, invert_apply, neg_neg, sq]

omit [NumberField K] in
theorem squares_spec (ha : Generic (collisionSet F) a) :
    ((spec a F) * invert (spec a F)).coeff 0 = ∑ v ∈ F.coeff.support, F.coeff v ^ 2 := by
  rw [squares, spec_support_eq_image ha, Finset.sum_image (support_separated F ha)]
  exact Finset.sum_congr rfl fun _ hu => congrArg (· ^ 2) (spec_coeff ha hu)

theorem scaled_integrality (ha : Generic (collisionSet F) a)
    (he : P * invert P = spec a F * invert (spec a F)) (d : K)
    (hd : ∀ v : FinitePlace K, ∀ u ∈ F.coeff.support, v (d * F.coeff u) ≤ 1)
    (i : ℤ) (v : FinitePlace K) : v (d * P.coeff i) ≤ 1 := by
  have hs : ∀ j, v ((d • spec a F).coeff j) ≤ 1 := by
    intro j
    rw [coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ (spec a F).coeff.support
    · rw [spec_support_eq_image ha] at hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      rw [spec_coeff ha hu]
      exact hd v u hu
    · simp [Finsupp.notMem_support_iff.mp hj]
  simpa only [coeff_smul, Finsupp.smul_apply, smul_eq_mul] using
    flip_finitePlace (flip_scaled he d) hs i

variable [IsTotallyReal K]

theorem real_energy (w : InfinitePlace K) (d : K) (P : LaurentPolynomial K) :
    (∑ i ∈ P.coeff.support, (w (d * P.coeff i)) ^ 2) =
      InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
        (d ^ 2 * (P * invert P).coeff 0) := by
  rw [squares, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w),
    Real.norm_eq_abs, sq_abs, ← mul_pow, map_pow]

theorem length_bound (ha : Generic (collisionSet F) a)
    (he : P * invert P = spec a F * invert (spec a F)) {d : K} (hne : d ≠ 0)
    (hd : ∀ v : FinitePlace K, ∀ u ∈ F.coeff.support, v (d * F.coeff u) ≤ 1) :
    (P.coeff.support.card : ℝ) ≤
      ∑ w : InfinitePlace K, InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
        (d ^ 2 * ∑ u ∈ F.coeff.support, F.coeff u ^ 2) := by
  calc
    _ = ∑ _i ∈ P.coeff.support, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ P.coeff.support, ∑ w : InfinitePlace K, (w (d * P.coeff i)) ^ 2 :=
      Finset.sum_le_sum fun i hi => arch_cost
        (mul_ne_zero hne (Finsupp.mem_support_iff.mp hi)) (scaled_integrality ha he d hd i)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [real_energy, he, squares_spec ha]

end RealFlip

/-- Uniform partial-reciprocal length bound over a totally real number
field. No assumption on the factorization or the affine rank is needed. -/
theorem outside_flip_bound_real {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {n : ℕ} (F : Laurent K n) :
    ∃ M : ℕ, Outside (fun a => ∀ A B : LaurentPolynomial K, spec a F = A * B →
      (A * RankOne.power (-1) B).coeff.support.card ≤ M) := by
  obtain ⟨d, hne, hd⟩ := RealFlip.denominator F
  obtain ⟨M, hM⟩ := exists_nat_gt
    (∑ w : InfinitePlace K, InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
      (d ^ 2 * ∑ u ∈ F.coeff.support, F.coeff u ^ 2))
  refine ⟨M, collisionSet F, fun a ha A B h => ?_⟩
  have he := flip_identity A B
  rw [← h, power_neg_one_eq_invert (_ * _), power_neg_one_eq_invert (spec a F)] at he
  exact_mod_cast ((RealFlip.length_bound ha he hne hd).trans hM.le)

end Schinzel
