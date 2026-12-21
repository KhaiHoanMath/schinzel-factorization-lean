module

public import Schinzel.Hermitian
public import Schinzel.RealFlip
public import Mathlib.NumberTheory.NumberField.CMField

@[expose] public section

/-!
# The conjugate reciprocal over a CM field

Conjugation can interchange two finite places. The Gauss norm argument
therefore controls the integral norm of a coefficient times its conjugate,
without requiring the coefficient itself to be integral. At every infinite
place this product becomes a squared modulus. Summing over the infinite
places again bounds the number of nonzero coefficients.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial NumberField
open scoped ComplexConjugate
namespace Hermitian
variable {K : Type*} [Field K] (σ : K ≃+* K) {P Q : LaurentPolynomial K}

theorem rev_smul (d : K) (P : LaurentPolynomial K) : rev σ (d • P) = σ d • rev σ P := by
  ext i
  rw [rev_coeff, coeff_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
    coeff_smul, Finsupp.smul_apply, smul_eq_mul, rev_coeff]

theorem flip_scaled (he : P * rev σ P = Q * rev σ Q) (d : K) :
    (d • P) * rev σ (d • P) = (d • Q) * rev σ (d • Q) := by
  rw [rev_smul, rev_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, he]

theorem energy (P : LaurentPolynomial K) :
    (P * rev σ P).coeff 0 = ∑ i ∈ P.coeff.support, P.coeff i * σ (P.coeff i) := by
  simp only [coeff_mul_apply_left, Finsupp.sum, add_zero, rev_coeff, neg_neg]

variable {n : ℕ} {a : Vec n} {F : Laurent K n}

theorem energy_spec (ha : Generic (collisionSet F) a) :
    ((spec a F) * rev σ (spec a F)).coeff 0 =
      ∑ v ∈ F.coeff.support, F.coeff v * σ (F.coeff v) := by
  rw [energy, spec_support_eq_image ha, Finset.sum_image (support_separated F ha)]
  exact Finset.sum_congr rfl fun _ hu =>
    congrArg (fun c => c * σ c) (RealFlip.spec_coeff ha hu)

variable [NumberField K]

theorem conjugate_integral {x : K} (h : ∀ v : FinitePlace K, v x ≤ 1) :
    ∀ v : FinitePlace K, v (σ x) ≤ 1 := by
  obtain ⟨y, rfl⟩ := finitePlace_le_one_iff.mp h
  exact finitePlace_le_one_iff.mpr ⟨RingOfIntegers.mapRingEquiv σ y, rfl⟩

/-- Even when a finite place is moved by the conjugation, the product
of a coefficient and its conjugate is integral at that place. -/
theorem flip_finitePlace (he : P * rev σ P = Q * rev σ Q)
    (hq : ∀ (v : FinitePlace K) (i : ℤ), v (Q.coeff i) ≤ 1) (i : ℤ) (v : FinitePlace K) :
    v (P.coeff i * σ (P.coeff i)) ≤ 1 := by
  obtain ⟨B, hb⟩ := RealFlip.exists_max v P
  obtain ⟨B', hb'⟩ := RealFlip.exists_max v (rev σ P)
  obtain ⟨C, hc⟩ := RealFlip.exists_max v Q
  obtain ⟨C', hc'⟩ := RealFlip.exists_max v (rev σ Q)
  have h := hb.mul hb'
  rw [he] at h
  have heq := h.unique (hc.mul hc')
  obtain ⟨j, hj⟩ := hc.2
  obtain ⟨k, hk⟩ := hc'.2
  have hv := hb'.1 (-i)
  rw [rev_coeff, neg_neg] at hv
  rw [map_mul]
  refine (mul_le_mul (hb.1 i) hv (v.val.nonneg _) ((v.val.nonneg _).trans (hb.1 i))).trans ?_
  rw [heq, ← hj, ← hk, rev_coeff]
  exact (mul_le_of_le_one_left (v.val.nonneg _) (hq v j)).trans
    (conjugate_integral σ (fun w => hq w (-k)) v)

theorem scaled_integrality (ha : Generic (collisionSet F) a)
    (he : P * rev σ P = spec a F * rev σ (spec a F)) (d : K)
    (hd : ∀ v : FinitePlace K, ∀ u ∈ F.coeff.support, v (d * F.coeff u) ≤ 1)
    (i : ℤ) (v : FinitePlace K) : v ((d * P.coeff i) * σ (d * P.coeff i)) ≤ 1 := by
  have hs : ∀ (w : FinitePlace K) (j : ℤ), w ((d • spec a F).coeff j) ≤ 1 := by
    intro w j
    rw [coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ (spec a F).coeff.support
    · rw [spec_support_eq_image ha] at hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      rw [RealFlip.spec_coeff ha hu]
      exact hd w u hu
    · simp [Finsupp.notMem_support_iff.mp hj]
  simpa only [coeff_smul, Finsupp.smul_apply, smul_eq_mul] using
    flip_finitePlace σ (flip_scaled σ he d) hs i v

variable (hσ : ∀ (φ : K →+* ℂ) (x : K), φ (σ x) = conj (φ x))

include hσ

theorem arch_cost {x : K} (hx : x ≠ 0)
    (hf : ∀ v : FinitePlace K, v (x * σ x) ≤ 1) :
    1 ≤ ∑ w : InfinitePlace K, (w x)^2 := by
  have h := RealFlip.arch_cost (mul_ne_zero hx ((map_ne_zero σ).mpr hx)) hf
  by_contra! hlt
  refine hlt.not_ge (h.trans (Finset.sum_le_sum fun w hw => ?_))
  have hw' := (Finset.single_le_sum (s := Finset.univ) (f := fun y : InfinitePlace K => y x ^ 2)
    (fun i _ => sq_nonneg _) hw).trans_lt hlt
  have he : w (σ x) = w x := by
    rw [← InfinitePlace.norm_embedding_eq, hσ, Complex.norm_conj, InfinitePlace.norm_embedding_eq]
  rw [map_mul, he, ← sq]
  exact pow_le_of_le_one (sq_nonneg _) hw'.le (by decide : (2 : ℕ) ≠ 0)

theorem arch_energy (w : InfinitePlace K) (d : K) (P : LaurentPolynomial K) :
    (∑ i ∈ P.coeff.support, (w (d * P.coeff i)) ^ 2) =
      (w.embedding (d * σ d * (P * rev σ P).coeff 0)).re := by
  rw [energy, Finset.mul_sum, map_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_mul_mul_comm, ← map_mul, map_mul w.embedding, hσ, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, InfinitePlace.norm_embedding_eq]

theorem length_bound (ha : Generic (collisionSet F) a)
    (he : P * rev σ P = spec a F * rev σ (spec a F)) {d : K} (hne : d ≠ 0)
    (hd : ∀ v : FinitePlace K, ∀ u ∈ F.coeff.support, v (d * F.coeff u) ≤ 1) :
    (P.coeff.support.card : ℝ) ≤
      ∑ w : InfinitePlace K, (w.embedding
        (d * σ d * ∑ u ∈ F.coeff.support, F.coeff u * σ (F.coeff u))).re := by
  calc
    _ = ∑ _i ∈ P.coeff.support, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ P.coeff.support, ∑ w : InfinitePlace K, (w (d * P.coeff i)) ^ 2 :=
      Finset.sum_le_sum fun i hi => arch_cost σ hσ
        (mul_ne_zero hne (Finsupp.mem_support_iff.mp hi)) (scaled_integrality σ ha he d hd i)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [arch_energy σ hσ, he, energy_spec σ ha]

theorem involutive_of_embeddings : Function.Involutive σ := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  intro x
  apply w.embedding.injective
  rw [hσ, hσ, starRingEnd_apply, starRingEnd_apply, star_star]

theorem outside_flip_bound (F : Laurent K n) :
    ∃ M : ℕ, Outside (fun a => ∀ A B : LaurentPolynomial K, spec a F = A * B →
      (A * rev σ B).coeff.support.card ≤ M) := by
  obtain ⟨d, hne, hd⟩ := RealFlip.denominator F
  obtain ⟨M, hM⟩ := exists_nat_gt (∑ w : InfinitePlace K, (w.embedding
    (d * σ d * ∑ u ∈ F.coeff.support, F.coeff u * σ (F.coeff u))).re)
  refine ⟨M, collisionSet F, fun a ha A B h => ?_⟩
  have he := flip_identity σ (involutive_of_embeddings σ hσ) A B
  rw [← h] at he
  exact_mod_cast ((length_bound σ hσ ha he hne hd).trans hM.le)

end Hermitian

/-- Every partial conjugate reciprocal of a specialization has uniformly
bounded length, off the collision hyperplanes, over any CM field. -/
theorem outside_flip_bound_cm {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {n : ℕ} (F : Laurent K n) :
    ∃ M : ℕ, Outside (fun a => ∀ A B : LaurentPolynomial K, spec a F = A * B →
      (A * Hermitian.rev (IsCMField.complexConj K).toRingEquiv B).coeff.support.card ≤ M) :=
  Hermitian.outside_flip_bound _ (IsCMField.complexEmbedding_complexConj K) F

end Schinzel
