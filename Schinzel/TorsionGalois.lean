module

public import Schinzel.PrimitiveDirection
public import Schinzel.PowerAvoid
public import Schinzel.TwistAvoid
public import Schinzel.TwistProduct
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-!
# Conjugates of torsion points over a number field

Let d = [K : ℚ] and let x have order n. When p does not divide n,
the rational conjugation x ↦ x^p, iterated d! times, fixes K. When
p divides n, the field K(x^p) cannot contain x if p > d + 1.
Indeed the relative cyclotomic degree is at least p−1. An automorphism
fixing K(x^p) and moving x then multiplies x by a primitive p-th root.
-/

noncomputable section
namespace Schinzel

open Module IntermediateField

variable {K : Type*} [Field K] [NumberField K]

/-- An automorphism of the algebraic closure over ℚ permutes the
embeddings of K. Its d!-th power fixes every one of them. -/
theorem factorial_power_fixes (τ : AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure K)
    (z : K) : (τ ^ (finrank ℚ K).factorial) (algebraMap K (AlgebraicClosure K) z) =
      algebraMap K (AlgebraicClosure K) z := by
  let E := K →ₐ[ℚ] AlgebraicClosure K
  let g : Equiv.Perm E := AlgEquiv.arrowCongr (AlgEquiv.refl (R := ℚ) (A₁ := K)) τ
  have hcard : Nat.card (Equiv.Perm E) ∣ (finrank ℚ K).factorial := by
    rw [Nat.card_perm]
    exact Nat.factorial_dvd_factorial (card_algHom_le_finrank ℚ K (AlgebraicClosure K))
  have hpow : g ^ (finrank ℚ K).factorial = 1 := by
    obtain ⟨m, hm⟩ := hcard
    rw [hm, pow_mul, pow_card_eq_one', one_pow]
  let ι : E := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have he (m : ℕ) : ((g ^ m) ι) z = (τ ^ m) (ι z) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply]
      change τ (((g ^ m) ι) z) = _
      rw [ih]
  exact (he _).symm.trans (by rw [hpow]; rfl)

/-- A rational conjugate given by a power coprime to the order of x
yields a K-conjugate by iteration, with exponent independent of x. -/
theorem torsion_power_conjugate {x : AlgebraicClosure K} {n a : ℕ}
    (hx : IsPrimitiveRoot x n) (hn : 0 < n) (ha : a.Coprime n) :
    ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ x = x ^ (a ^ (finrank ℚ K).factorial) := by
  let : IsAlgClosure ℚ (AlgebraicClosure K) :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)⟩
  have hconj : IsConjRoot ℚ (x ^ a) x := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hx hn,
      ← Polynomial.cyclotomic_eq_minpoly_rat (hx.pow_of_coprime a ha) hn]
  obtain ⟨τ, ht⟩ := hconj.exists_algEquiv
  have he (i : ℕ) : (τ^i) x = x ^ (a^i) := by
    induction i with
    | zero => rw [pow_zero, pow_zero, pow_one, AlgEquiv.one_apply]
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, ht, ← pow_mul, pow_succ' a]
  refine ⟨AlgEquiv.ofRingEquiv (f := (τ ^ (finrank ℚ K).factorial).toRingEquiv)
    (factorial_power_fixes τ), he _⟩

/-- The elementary degree inequality used in the ramified case.
The loss in the lower bound is at most the degree of K. -/
theorem torsion_not_in_power_field {x : AlgebraicClosure K} {p m : ℕ}
    (hx : IsPrimitiveRoot x (p*m)) (hm : 0 < m) (hp : p.Prime)
    (hlarge : finrank ℚ K + 1 < p) : x ∉ K⟮x ^ p⟯ := by
  let E := K⟮x ^ p⟯
  have hn := Nat.mul_pos hp.pos hm
  have hxp : IsPrimitiveRoot (x ^ p) m := hx.pow hn rfl
  have hE : finrank K E ≤ m.totient := by
    rw [show finrank K E = (minpoly K (x ^ p)).natDegree from
      adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    have hdiv := minpoly.dvd_map_of_isScalarTower ℚ K (x ^ p)
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hxp hm, Polynomial.map_cyclotomic] at hdiv
    rw [← Polynomial.natDegree_cyclotomic m K]
    exact Polynomial.natDegree_le_of_dvd hdiv (Polynomial.cyclotomic_ne_zero m K)
  have hsmall : finrank ℚ E < (p*m).totient := by
    rw [← finrank_mul_finrank ℚ K E]
    refine (Nat.mul_le_mul_left _ hE).trans_lt
      ((Nat.mul_lt_mul_of_pos_right ?_ (Nat.totient_pos.mpr hm)).trans_le
        (Nat.totient_super_multiplicative p m))
    rw [Nat.totient_prime hp]
    omega
  intro hmem
  let y : E := ⟨x, hmem⟩
  let : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have hy : IsPrimitiveRoot y (p*m) := by
    exact (IsPrimitiveRoot.map_iff_of_injective
      (algebraMap E (AlgebraicClosure K)).injective).mp hx
  have hle := minpoly.natDegree_le (A := ℚ) y
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hy hn, Polynomial.natDegree_cyclotomic] at hle
  exact hsmall.not_ge hle

/-- If p divides the order, a nontrivial conjugation over K(x^p)
gives the required multiplier. This needs only p > [K:ℚ] + 1. -/
theorem torsion_translate_conjugate {x : (AlgebraicClosure K)ˣ}
    (hx : IsOfFinOrder x) {p : ℕ} (hp : p.Prime) (hlarge : finrank ℚ K + 1 < p)
    (hdiv : p ∣ orderOf x) :
    ∃ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (ω : (AlgebraicClosure K)ˣ),
      orderOf ω = p ∧ Units.map σ.toRingEquiv.toMonoidHom x = x * ω := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hdiv
  have hm' : 0 < m := by
    have ht := orderOf_pos_iff.mpr hx
    rw [hm] at ht
    exact Nat.pos_of_ne_zero fun he => by simp [he] at ht
  let y := (x : AlgebraicClosure K)
  have hy : IsPrimitiveRoot y (p*m) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hm)
  let E := K⟮y ^ p⟯
  have hn : y ∉ Set.range (algebraMap E (AlgebraicClosure K)) := by
    rintro ⟨z, hz⟩
    have hz' : algebraMap E (AlgebraicClosure K) z ∈ E := z.property
    rw [hz] at hz'
    exact torsion_not_in_power_field hy hm' hp hlarge hz'
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at hn
  push Not at hn
  obtain ⟨τ, ht⟩ := hn
  have ht' : τ (y^p) = y^p := τ.commutes ⟨y^p, mem_adjoin_simple_self K _⟩
  let σ := τ.restrictScalars K
  let z := Units.map σ.toRingEquiv.toMonoidHom x
  have hz : z ≠ x := fun h => ht (congrArg Units.val h)
  have hzp : z^p = x^p := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    change (τ y)^p = y^p
    rwa [← map_pow]
  refine ⟨σ, z/x, orderOf_eq_prime ?_ (mt div_eq_one.mp hz), ?_⟩
  · rw [div_pow, div_eq_one]
    exact hzp
  · exact (mul_div_cancel _ _).symm

/-- Conjugacy dichotomy for a torsion point. Both possibilities are
formulated in the unit group, so integer exponents are permitted. -/
theorem torsion_galois {x : (AlgebraicClosure K)ˣ}
    (hx : IsOfFinOrder x) {p : ℕ} (hp : p.Prime) (hlarge : finrank ℚ K + 1 < p) :
    ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      Units.map σ.toRingEquiv.toMonoidHom x = x ^ (p ^ (finrank ℚ K).factorial) ∨
        ∃ ω : (AlgebraicClosure K)ˣ, orderOf ω = p ∧
          Units.map σ.toRingEquiv.toMonoidHom x = x * ω := by
  by_cases hd : p ∣ orderOf x
  · obtain ⟨σ, ω, hw, he⟩ := torsion_translate_conjugate hx hp hlarge hd
    exact ⟨σ, Or.inr ⟨ω, hw, he⟩⟩
  have hroot : IsPrimitiveRoot (x : AlgebraicClosure K) (orderOf x) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf x)
  obtain ⟨σ, hs⟩ := torsion_power_conjugate hroot (orderOf_pos_iff.mpr hx)
    (hp.coprime_iff_not_dvd.mpr hd)
  exact ⟨σ, Or.inl (Units.ext (hs.trans (Units.val_pow_eq_pow_val x _).symm))⟩

section Specialization

open LaurentPolynomial
variable {n : ℕ}

/-- Laurent evaluation is equivariant, also for negative exponents. -/
theorem eval₂_conjugate_unit (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : (AlgebraicClosure K)ˣ) (A : LaurentPolynomial K) :
    eval₂ (algebraMap K (AlgebraicClosure K)) (Units.map σ.toRingEquiv.toMonoidHom x) A =
      σ (eval₂ (algebraMap K (AlgebraicClosure K)) x A) := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | single i c =>
    rw [single_eq_C_mul_T, eval₂_C_mul_T, eval₂_C_mul_T, map_mul, σ.commutes, ← map_zpow]
    rfl

omit [NumberField K] in
theorem eval₂_scaled_direction (a : Vec n) (d : ℤ) (x : (AlgebraicClosure K)ˣ)
    (J : Laurent K n) :
    eval₂ (algebraMap K (AlgebraicClosure K)) x (spec (d • a) J) =
      eval₂ (algebraMap K (AlgebraicClosure K)) (x^d) (spec a J) := by
  induction J using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single v c =>
    rw [spec_single, spec_single, single_eq_C_mul_T, single_eq_C_mul_T,
      eval₂_C_mul_T, eval₂_C_mul_T, dotProduct_smul, smul_eq_mul, _root_.zpow_mul]

omit [NumberField K] in
theorem eval₂_geometric_spec (a : Vec n) (x : (AlgebraicClosure K)ˣ) (J : Laurent K n) :
    eval₂ (RingHom.id (AlgebraicClosure K)) x (spec a (geometric J)) =
      eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a J) := by
  unfold geometric
  induction J using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single v c =>
    rw [AddMonoidAlgebra.mapRingHom_single, spec_single, spec_single, single_eq_C_mul_T,
      single_eq_C_mul_T, eval₂_C_mul_T, eval₂_C_mul_T]
    rfl

omit [NumberField K] in
private theorem deck_monomial (ω : Kˣ) (a v : Vec n) (c : K) :
    deck ω a (AddMonoidAlgebra.single v c) =
      AddMonoidAlgebra.single v ((ω ^ dotProduct v a).val * c) := by
  ext w
  rw [← deck_twist, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  split
  · next h => rw [h]
  · exact mul_zero _

omit [NumberField K] in
/-- The direction a=dv and the twist in direction v combine at x
as evaluation at (x^d ω)^v. -/
theorem eval₂_deck_scaled (v : Vec n) (d : ℤ) (x ω : (AlgebraicClosure K)ˣ)
    (J : Laurent K n) :
    eval₂ (RingHom.id (AlgebraicClosure K)) x (spec (d • v) (deck ω v (geometric J))) =
      eval₂ (algebraMap K (AlgebraicClosure K)) (x ^ d * ω) (spec v J) := by
  unfold geometric
  induction J using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single w c =>
    rw [AddMonoidAlgebra.mapRingHom_single, deck_monomial, spec_single, spec_single,
      single_eq_C_mul_T, single_eq_C_mul_T, eval₂_C_mul_T, eval₂_C_mul_T,
      dotProduct_smul, smul_eq_mul, _root_.zpow_mul, mul_zpow, Units.val_mul, RingHom.id_apply]
    rw [mul_comm ((ω ^ dotProduct w v).val), mul_assoc,
      mul_comm ((ω ^ dotProduct w v).val)]

/-- A single pair of equations detects every torsion zero of every
specialization. The power substitution uses only p and K. The other
equation is any polynomial divisible over the algebraic closure by
all nontrivial twists of order p. No primitivity of the line is assumed. -/
theorem torsion_spec_zero {J G : Laurent K n} {p : ℕ} (hp : p.Prime)
    (hlarge : finrank ℚ K + 1 < p)
    (hG : ∀ ω : (AlgebraicClosure K)ˣ, orderOf ω = p → ∀ v : Vec n,
      (∃ i, ¬ (p : ℤ) ∣ v i) → deck ω v (geometric J) ∣ geometric G)
    {a : Vec n} {x : (AlgebraicClosure K)ˣ}
    (hJ : eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a J) = 0)
    (hx : ∃ k : ℕ, 0 < k ∧ x ^ k = 1) :
    eval₂ (algebraMap K (AlgebraicClosure K)) x
      (spec a (pull (((p ^ (finrank ℚ K).factorial : ℕ) : ℤ) • (1 : Mat n)) J * G)) = 0 := by
  rw [map_mul, map_mul, mul_eq_zero, spec_pull, Matrix.smul_mulVec, Matrix.one_mulVec]
  by_cases ha : a = 0
  · left
    simpa [ha] using hJ
  obtain ⟨g, v, _, rfl, hv⟩ := exists_p_primitive ha hp
  let d := (g:ℤ)
  rw [eval₂_scaled_direction] at hJ
  obtain ⟨σ, hs⟩ := torsion_galois (x := x^d) (isOfFinOrder_iff_pow_eq_one.mpr hx).zpow hp hlarge
  have hz := eval₂_conjugate_unit σ (x ^ d) (spec v J)
  rw [hJ, map_zero] at hz
  rcases hs with hs|⟨ω, hw, hs⟩
  · left
    rw [hs] at hz
    rw [smul_comm, eval₂_scaled_direction, eval₂_scaled_direction, zpow_natCast]
    exact hz
  · right
    rw [hs] at hz
    rw [← eval₂_geometric_spec]
    apply eval₂_zero_of_dvd (map_dvd (spec (d • v)) (hG ω hw v hv))
    rw [eval₂_deck_scaled]
    exact hz

/-- Over the ground field one auxiliary equation cuts out all
specialized torsion zeros of J. The condition 2 ≤ n rules out the
case of a zero-dimensional torus hypersurface. -/
theorem exists_torsion_detector {J : Laurent K n} (hn : 2 ≤ n) (hj : Irreducible J)
    (hr : FullRank J) :
    ∃ H : Laurent K n, ¬ J ∣ H ∧
      ∀ (a : Vec n) (x : (AlgebraicClosure K)ˣ),
        eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a J) = 0 →
        (∃ k : ℕ, 0 < k ∧ x ^ k = 1) →
        eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a H) = 0 := by
  let _ := laurent_ufd K n
  obtain ⟨N, hN⟩ := twist_avoid hj hr
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (N + finrank ℚ K + 2)
  obtain ⟨G, hnG, hG⟩ := exists_twist_product hj hp (hN p hp (by omega))
  let m := p ^ (finrank ℚ K).factorial
  have hm : 1 < m := one_lt_pow₀ hp.one_lt (Nat.factorial_pos _).ne'
  refine ⟨pull ((m:ℤ) • (1 : Mat n)) J * G, ?_, ?_⟩
  · exact fun hd => (hj.prime.dvd_or_dvd hd).elim (not_dvd_power_pull hn hj hr hm) hnG
  · intro a x hJ hx
    exact torsion_spec_zero hp (by omega) hG hJ hx

end Specialization
end Schinzel
