module

public import Schinzel.NormFlip
public import Schinzel.TorsionZeros
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-!
# Proper power roots and the rational norm

Away from torsion, the roots of the norm of a specialization with
irreducible core form a single orbit. No two elements of this orbit
can be related by raising to an exponent greater than one.
-/

noncomputable section
namespace Schinzel

open Polynomial

/-- If two embeddings identify a number with a proper power of itself,
all its iterated powers are roots of the same minimal polynomial. -/
private theorem no_conjugate_power {E L : Type*} [Field E] [NumberField E]
    [Field L] [CharZero L] (ι φ : E →+* L) {z : E} {p : ℕ} (hp : 1 < p)
    (hinj : Function.Injective (fun i : ℕ => z ^ i)) (he : φ (z ^ p) = ι z) : False := by
  classical
  let g := minpoly ℚ z
  have hg : g ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)
  have hall (k : ℕ) : aeval (z ^ (p ^ k)) g = 0 := by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      apply (map_eq_zero_iff φ.toRatAlgHom φ.injective).mp
      rw [pow_succ', pow_mul, ← aeval_algHom_apply, map_pow,
        show φ.toRatAlgHom (z ^ p) = ι.toRatAlgHom z from he,
        ← map_pow, aeval_algHom_apply, ih, map_zero]
  refine Set.infinite_range_of_injective (hinj.comp (Nat.pow_right_injective hp))
    ((g.aroots E).finite_toSet.subset ?_)
  rintro _ ⟨k, rfl⟩
  exact mem_aroots.mpr ⟨hg, hall k⟩

variable {K : Type*} [Field K] [NumberField K] {Q : ℤ[X]}

/-- The norm vanishes precisely when one conjugate vanishes. -/
private theorem norm_eval_iff {P : LaurentPolynomial K}
    (hq : Associated (rationalNorm P) (Q.map (algebraMap ℤ ℚ)).toLaurent)
    (x : (AlgebraicClosure K)ˣ) :
    aeval x.val Q = 0 ↔ ∃ σ : K →ₐ[ℚ] AlgebraicClosure K,
      LaurentPolynomial.eval₂ σ.toRingHom x P = 0 := by
  classical
  let L := AlgebraicClosure K
  have h := (hq.map (LaurentPolynomial.eval₂ (algebraMap ℚ L) x)).eq_zero_iff.symm
  rw [LaurentPolynomial.eval₂_toLaurent, ← aeval_def, aeval_map_algebraMap] at h
  rw [h]
  have hn := congrArg (LaurentPolynomial.eval₂ (RingHom.id L) x) (rationalNorm_spec P)
  rw [LaurentPolynomial.eval₂_mapRingHom, RingHom.id_comp, map_prod] at hn
  rw [hn, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, LaurentPolynomial.eval₂_mapRingHom,
    RingHom.id_comp]

variable {n : ℕ} {a : Vec n} {J : Laurent K n} {f : K[X]} [hf : Fact (Irreducible f)]

/-- If a root of the core is a proper power in its own field, the root
is a zero of the rational norm but its nontorsion power root is not. -/
theorem norm_power_root
    (hq : Associated (spec a (rationalNorm J)) (Q.map (algebraMap ℤ ℚ)).toLaurent)
    (ha : spec a J ≠ 0) (h0 : f.coeff 0 ≠ 0)
    (he : Associated (core (spec a J)) f.toLaurent) {z : AdjoinRoot f} {p : ℕ}
    (hp : 1 < p) (hz : z ^ p = AdjoinRoot.root f)
    (hinj : Function.Injective (fun i : ℕ => z ^ i)) :
    aeval (z ^ p) Q = 0 ∧ aeval z Q ≠ 0 := by
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.out.ne_zero).basis
  let _ : NumberField (AdjoinRoot f) := NumberField.of_module_finite K _
  let ι : AdjoinRoot f →+* AlgebraicClosure K :=
    (IsAlgClosed.lift : AdjoinRoot f →ₐ[K] AlgebraicClosure K).toRingHom
  have hr : AdjoinRoot.root f ≠ 0 := by
    intro h
    have hv := AdjoinRoot.eval₂_root f
    rw [h, eval₂_at_zero, map_eq_zero_iff _ (AdjoinRoot.of f).injective] at hv
    exact h0 hv
  rw [spec_rationalNorm] at hq
  have hi (v : AdjoinRoot f) (hv : v ≠ 0) :
      aeval v Q = 0 ↔ ∃ σ : K →ₐ[ℚ] AlgebraicClosure K,
        LaurentPolynomial.eval₂ σ.toRingHom
          (Units.mk0 (ι v) ((map_ne_zero_iff _ ι.injective).mpr hv)) (spec a J) = 0 := by
    rw [← norm_eval_iff hq, Units.val_mk0]
    change _ ↔ aeval (ι.toIntAlgHom v) Q = 0
    rw [aeval_algHom_apply, map_eq_zero_iff ι.toIntAlgHom ι.injective]
  constructor
  · rw [hz, hi _ hr]
    refine ⟨(ι.comp (AdjoinRoot.of f)).toRatAlgHom, ?_⟩
    apply eval₂_zero_of_dvd (he.symm.dvd.trans (isCore_core ha).dvd)
    rw [LaurentPolynomial.eval₂_toLaurent, Units.val_mk0]
    exact (hom_eval₂ f (AdjoinRoot.of f) ι (AdjoinRoot.root f)).symm.trans
      (by rw [AdjoinRoot.eval₂_root, map_zero])
  · intro h
    have hz0 : z ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow (by omega)] at hz
      exact hr hz.symm
    obtain ⟨σ, hσ⟩ := (hi z hz0).mp h
    obtain ⟨D, hd, ht⟩ := (isCore_core ha).split
    have hs := eval₂_zero_of_dvd hd.dvd hσ
    rw [map_mul, mul_eq_zero] at hs
    have hc := hs.resolve_right (by
      intro hh
      obtain ⟨k, hk, heq⟩ := ht.root hh
      have heq' := congrArg Units.val heq
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at heq'
      apply hk.ne'
      apply hinj
      apply ι.injective
      simp only [map_pow, heq', pow_zero, map_one])
    have hroot := eval₂_zero_of_dvd he.dvd hc
    rw [LaurentPolynomial.eval₂_toLaurent, Units.val_mk0] at hroot
    exact no_conjugate_power ι (AdjoinRoot.lift _ _ hroot) hp hinj
      (by rw [hz, AdjoinRoot.lift_root])

end Schinzel
