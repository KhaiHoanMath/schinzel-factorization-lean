module

public import Mathlib.FieldTheory.Extension
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Schinzel.GaussPower
public import Schinzel.BoxWidth
public import Schinzel.RankOneLaurent
public import Mathlib.Analysis.Polynomial.MahlerMeasure

@[expose] public section

/-!
# Mahler measure along lines

For any complex embedding the measure of a monic factor on a line is
bounded by the coefficient sum of the original Laurent polynomial divided
by the modulus of the leading term. This gives a direction-independent
bound on the p-th power of the measure of a possible p-th root.
-/

noncomputable section
namespace Schinzel
open Polynomial

variable {K E : Type*} [Field K] [Field E] {f : K[X]} {p : ℕ} {z : AdjoinRoot f}

theorem mahler_minpoly_embeddings [CharZero K] [Algebra K E] [FiniteDimensional K E]
    [Algebra K ℂ] (b : PowerBasis K E) [Fintype (E →ₐ[K] ℂ)] :
    ((minpoly K b.gen).map (algebraMap K ℂ)).mahlerMeasure =
      ∏ σ : E →ₐ[K] ℂ, max 1 ‖σ b.gen‖ := by
  let G : ℂ[X] →* ℝ := {
    toFun := mahlerMeasure
    map_one' := mahlerMeasure_one
    map_mul' := mahlerMeasure_mul }
  rw [minpoly_map_eq_prod_embeddings b]
  change G _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun σ _ => mahlerMeasure_X_sub_C (σ b.gen)

/-- Mahler measure of a power of a generator, in a fixed archimedean embedding. -/
theorem mahler_root_pow_general [CharZero K] [hf : Fact (Irreducible f)]
    (hz : z ^ p = AdjoinRoot.root f) (v : K →+* ℂ) :
    (f.map v).mahlerMeasure =
      ‖v f.leadingCoeff‖ * ((minpoly K z).map v).mahlerMeasure ^ p := by
  let _ : Algebra K ℂ := v.toAlgebra
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.out.ne_zero).basis
  let b := powerBasisOfRootPow hf.out.ne_zero hz
  let a := AdjoinRoot.powerBasis hf.out.ne_zero
  let _ : Fintype (AdjoinRoot f →ₐ[K] ℂ) := PowerBasis.AlgHom.fintype a
  have hb := mahler_minpoly_embeddings b
  have ha := mahler_minpoly_embeddings a
  have hb' : b.gen = z := rfl
  have ha' : a.gen = AdjoinRoot.root f := rfl
  have hv : algebraMap K ℂ = v := rfl
  rw [hv, hb'] at hb
  rw [hv, ha', AdjoinRoot.minpoly_root hf.out.ne_zero, Polynomial.map_mul,
    Polynomial.map_C, mahlerMeasure_mul, mahlerMeasure_const, ← hz] at ha
  rw [hb, ← Finset.prod_pow]
  simp_rw [map_pow, norm_pow] at ha
  simp_rw [max_pow_of_nonneg zero_le_one (norm_nonneg _), one_pow]
  rw [← ha, mul_left_comm, ← norm_mul, ← map_mul,
    mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf.out.ne_zero), map_one, norm_one, mul_one]

variable {n : ℕ} {J : Laurent K n} {a : Vec n}

/-- Each exponent of the shifted polynomial comes from a unique original term. -/
private theorem shifted_term (ha : Generic (collisionSet J) a)
    {g : K[X]} {s : ℤ} (he : spec a J = g.toLaurent * LaurentPolynomial.T s)
    (i : ℕ) (hi : i ∈ g.support) :
    ∃ u ∈ J.coeff.support, line a u = (i : ℤ) + s ∧ J.coeff u = g.coeff i := by
  have hh : (spec a J).coeff ((i : ℤ) + s) = g.coeff i := by
    rw [he, LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
      add_neg_cancel_right, LaurentPolynomial.coeff_toLaurent]
    exact Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding.injective) _ _
  have hmem : (i : ℤ) + s ∈ (spec a J).coeff.support :=
    Finsupp.mem_support_iff.mpr (hh.symm ▸ mem_support_iff.mp hi)
  rw [spec_support_eq_image ha] at hmem
  obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
  refine ⟨u, hu, heq, ?_⟩
  rw [← heq] at hh
  exact (Finsupp.mapDomain_apply' _ _ (Set.Subset.refl _) (support_separated J ha) hu).symm.trans hh

/-- The coefficient sum at one infinite place. -/
def coefficientSum (J : Laurent K n) (v : K →+* ℂ) : ℝ :=
  ∑ u ∈ J.coeff.support, ‖v (J.coeff u)‖

private theorem shifted_measure (ha : Generic (collisionSet J) a)
    {g : K[X]} {s : ℤ} (he : spec a J = g.toLaurent * LaurentPolynomial.T s)
    (v : K →+* ℂ) :
    (g.map v).mahlerMeasure ≤ coefficientSum J v := by
  classical
  refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
  rw [Polynomial.sum_def, coefficientSum]
  have hc (i : ℕ) (hi : i ∈ (g.map v).support) :
      ∃ u ∈ J.coeff.support, line a u = (i : ℤ) + s ∧ J.coeff u = g.coeff i := by
    apply shifted_term ha he i
    have hn := mem_support_iff.mp hi
    rw [coeff_map] at hn
    exact mem_support_iff.mpr (fun h => hn (by rw [h, map_zero]))
  choose! d hd heq hv using hc
  apply Finset.sum_le_sum_of_injOn d
  · intro i hi j hj h
    have h' := (heq i hi).symm.trans ((congrArg (line a) h).trans (heq j hj))
    exact Nat.cast_injective (add_right_cancel h')
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact hd _ hi
  · intro i hi
    rw [hv i hi, coeff_map]
  · intro _ _ _
    exact norm_nonneg _

/-- A bound independent of the direction, with the leading coefficient
allowed to vary over the entire support. -/
def measureBound (J : Laurent K n) (v : K →+* ℂ) : ℝ :=
  ∑ u ∈ J.coeff.support, coefficientSum J v / ‖v (J.coeff u)‖

theorem monic_measure_le_of_spec (hJ : J ≠ 0) (ha : Generic (collisionSet J) a)
    (hf : f.coeff 0 ≠ 0) (hd : f.toLaurent ∣ spec a J) (v : K →+* ℂ) :
    (f.map v).mahlerMeasure / ‖v f.leadingCoeff‖ ≤ measureBound J v := by
  have hn := spec_ne_zero hJ ha
  obtain ⟨g, s, hg, he⟩ := exists_ordinary_shift hn
  have hg' : g ≠ 0 := by rintro rfl; simp at hg
  have hlead : g.natDegree ∈ g.support := mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hg')
  obtain ⟨u, hu, _, hu'⟩ := shifted_term ha he g.natDegree hlead
  have hbound := shifted_measure ha he v
  have hfg : f ∣ g := by
    apply (RankOne.toLaurent_dvd_iff hf).mp
    rw [he] at hd
    exact hd.trans (associated_mul_unit_left _ _ (LaurentPolynomial.isUnit_T _)).dvd
  have hc : ∀ u ∈ J.coeff.support, 0 ≤ coefficientSum J v / ‖v (J.coeff u)‖ := by
    intro u _
    exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum hc hu)
  change J.coeff u = g.leadingCoeff at hu'
  rw [hu']
  have hp : 0 < ‖v g.leadingCoeff‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff v v.injective).mpr (leadingCoeff_ne_zero.mpr hg'))
  rw [le_div_iff₀ hp]
  refine le_trans ?_ hbound
  obtain ⟨q, rfl⟩ := hfg
  rw [leadingCoeff_mul, map_mul, norm_mul] at hp
  rw [leadingCoeff_mul, map_mul, norm_mul, Polynomial.map_mul, mahlerMeasure_mul,
    ← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul hp.ne')]
  apply mul_le_mul_of_nonneg_left _ (mahlerMeasure_nonneg _)
  simpa only [leadingCoeff_map_of_injective v.injective] using leadingCoeff_le_mahlerMeasure (q.map v)

/-- A possible p-th root in the same field has Mahler measure at most
the p-th root of a fixed constant at each embedding. -/
theorem mahler_root_pow_le [CharZero K] [hi : Fact (Irreducible f)]
    (hJ : J ≠ 0) (ha : Generic (collisionSet J) a)
    (hf : f.coeff 0 ≠ 0) (hd : f.toLaurent ∣ spec a J)
    (hz : z ^ p = AdjoinRoot.root f) (v : K →+* ℂ) :
    ((minpoly K z).map v).mahlerMeasure ^ p ≤ measureBound J v := by
  have hn : ‖v f.leadingCoeff‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero_iff v v.injective).mpr (leadingCoeff_ne_zero.mpr hi.out.ne_zero))
  have h := monic_measure_le_of_spec hJ ha hf hd v
  rwa [mahler_root_pow_general hz v, mul_div_cancel_left₀ _ hn] at h

variable [NumberField K]

/-- The bound applies to all complex embeddings with the same cutoff. -/
theorem mahler_root_cutoff (hJ : J ≠ 0) {δ : ℝ} (hδ : 1 < δ) :
    ∃ N : ℕ, ∀ {a : Vec n}, Generic (collisionSet J) a →
      ∀ {f : K[X]} [Fact (Irreducible f)], f.coeff 0 ≠ 0 → f.toLaurent ∣ spec a J →
      ∀ {p : ℕ} {z : AdjoinRoot f}, z ^ p = AdjoinRoot.root f →
      N < p → ∀ v : K →+* ℂ, ((minpoly K z).map v).mahlerMeasure < δ := by
  choose N hN using fun v : K →+* ℂ => pow_unbounded_of_one_lt (measureBound J v) hδ
  refine ⟨Finset.univ.sup N, ?_⟩
  intro a ha f _ hf hd p z hz hp v
  by_contra! h
  have hle := pow_le_pow_right₀ hδ.le
    ((Finset.le_sup (f := N) (Finset.mem_univ v)).trans hp.le)
  exact (hN v).not_ge (hle.trans ((pow_le_pow_left₀ (zero_le_one.trans hδ.le) h p).trans
    (mahler_root_pow_le hJ ha hf hd hz v)))

section Absolute
variable [NumberField E] [Algebra K E] [FiniteDimensional K E]

/-- Every absolute conjugate over ℚ occurs in a relative polynomial for
at least one complex embedding of the coefficient field. -/
theorem absolute_minpoly_dvd_embeddings (K : Type*) [Field K] [NumberField K]
    [Algebra K E] [FiniteDimensional K E] (x : E) :
    (minpoly ℚ x).map (algebraMap ℚ ℂ) ∣ ∏ v : K →+* ℂ, (minpoly K x).map v := by
  have hm := (minpoly.monic (IsIntegral.of_finite ℚ x)).map (algebraMap ℚ ℂ)
  have hp : (∏ v : K →+* ℂ, (minpoly K x).map v).Monic :=
    monic_prod_of_monic _ _ fun v _ => (minpoly.monic (IsIntegral.of_finite K x)).map v
  have hs : (minpoly ℚ x).Separable := Algebra.IsSeparable.isSeparable ℚ x
  rw [IsAlgClosed.dvd_iff_roots_le_roots hm.ne_zero hp.ne_zero,
    Multiset.le_iff_subset (nodup_roots hs.map)]
  intro y hy
  rw [mem_roots hm.ne_zero, IsRoot.def, eval_map, ← aeval_def] at hy
  obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun s => ⟨IsIntegral.of_finite ℚ s, IsAlgClosed.splits _⟩) hy
  rw [mem_roots hp.ne_zero, IsRoot.def, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (σ.toRingHom.comp (algebraMap K E)))
  rw [eval_map, ← hσ]
  change eval₂ (σ.toRingHom.comp (algebraMap K E)) (σ.toRingHom x) (minpoly K x) = 0
  rw [← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

/-- Absolute Mahler measure is at most the product of the relative
Mahler measures. The possible repetition of roots is harmless. -/
theorem absolute_mahler_le_prod (K : Type*) [Field K] [NumberField K]
    [Algebra K E] [FiniteDimensional K E] (x : E) :
    ((minpoly ℚ x).map (algebraMap ℚ ℂ)).mahlerMeasure ≤
      ∏ v : K →+* ℂ, ((minpoly K x).map v).mahlerMeasure := by
  let G : ℂ[X] →* ℝ := {
    toFun := mahlerMeasure
    map_one' := mahlerMeasure_one
    map_mul' := mahlerMeasure_mul }
  obtain ⟨g, hg⟩ := absolute_minpoly_dvd_embeddings K x
  have hm := (minpoly.monic (IsIntegral.of_finite ℚ x)).map (algebraMap ℚ ℂ)
  have hp : (∏ v : K →+* ℂ, (minpoly K x).map v).Monic :=
    monic_prod_of_monic _ _ fun v _ => (minpoly.monic (IsIntegral.of_finite K x)).map v
  rw [hg] at hp
  have hg' := hm.of_mul_monic_left hp
  have h : 1 ≤ g.mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by rw [hg'.leadingCoeff, norm_one])
  change _ ≤ ∏ v : K →+* ℂ, G ((minpoly K x).map v)
  rw [← map_prod, hg]
  exact (le_mul_of_one_le_right (mahlerMeasure_nonneg _) h).trans_eq (mahlerMeasure_mul _ _).symm

end Absolute

/-- The p-th power of the absolute Mahler measure is bounded by a
constant depending only on the original equation and ground field. -/
theorem absolute_mahler_root_pow_le [hi : Fact (Irreducible f)]
    (hJ : J ≠ 0) (ha : Generic (collisionSet J) a)
    (hf : f.coeff 0 ≠ 0) (hd : f.toLaurent ∣ spec a J)
    (hz : z ^ p = AdjoinRoot.root f) :
    ((minpoly ℚ z).map (algebraMap ℚ ℂ)).mahlerMeasure ^ p ≤
      ∏ v : K →+* ℂ, measureBound J v := by
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hi.out.ne_zero).basis
  let _ : NumberField (AdjoinRoot f) := NumberField.of_module_finite K _
  refine (pow_le_pow_left₀ (mahlerMeasure_nonneg _) (absolute_mahler_le_prod K z) p).trans ?_
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (mahlerMeasure_nonneg _) _)
    (fun v _ => mahler_root_pow_le hJ ha hf hd hz v)

/-- A degree-independent lower bound for a fixed power of absolute
Mahler measure restricts p to a finite set. In particular the exponent
two can be used with a squared Mahler measure estimate. -/
theorem mahler_prime_cutoff (hJ : J ≠ 0) (d : ℕ) {δ : ℝ} (hδ : 1 < δ) :
    ∃ N : ℕ, ∀ {a : Vec n}, Generic (collisionSet J) a →
      ∀ {f : K[X]} [Fact (Irreducible f)], f.coeff 0 ≠ 0 → f.toLaurent ∣ spec a J →
      ∀ {p : ℕ} {z : AdjoinRoot f}, z ^ p = AdjoinRoot.root f → IsIntegral ℤ z →
      δ ≤ ((minpoly ℤ z).map (algebraMap ℤ ℂ)).mahlerMeasure ^ d → p ≤ N := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((∏ v : K →+* ℂ, measureBound J v) ^ d) hδ
  refine ⟨N, ?_⟩
  intro a ha f _ hf hd p z hz hi h
  have he := absolute_mahler_root_pow_le hJ ha hf hd hz
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq] at he
  by_contra! hp
  apply hN.not_ge
  refine (pow_le_pow_right₀ hδ.le hp.le).trans ?_
  refine (pow_le_pow_left₀ (zero_le_one.trans hδ.le) h p).trans ?_
  rw [← pow_mul, mul_comm d, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (mahlerMeasure_nonneg _) _) he d

end Schinzel
