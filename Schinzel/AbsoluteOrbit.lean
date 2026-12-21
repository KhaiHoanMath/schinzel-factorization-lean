module

public import Schinzel.Galois
public import Schinzel.Autocorrelation
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

/-!
# The absolute norm of a Laurent polynomial

The product over all embeddings of a number field descends coefficientwise
to the rationals. Upon extending the coefficients back to the number field,
the original polynomial divides this norm.
-/

noncomputable section
namespace Schinzel

open AddMonoidAlgebra
variable {n : ℕ} {G : Type*} [AddCommGroup G]

theorem laurent_map_injective {E L : Type*} [Field E] [Field L] (φ : E →+* L) :
    Function.Injective (mapRingHom G φ) := by
  intro P Q h
  ext v
  apply φ.injective
  rw [← coeff_mapRingHom φ, ← coeff_mapRingHom φ, h]

theorem laurent_map_pull {E L : Type*} [Field E] [Field L] (φ : E →+* L)
    (U : Mat n) (P : Laurent E n) :
    mapRingHom (Vec n) φ (pull U P) = pull U (mapRingHom (Vec n) φ P) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom φ U.vecMulLinear.toAddMonoidHom) P

variable {K : Type*} [Field K] [NumberField K]

theorem exists_rationalNorm (J : AddMonoidAlgebra K G) :
    ∃ Q : AddMonoidAlgebra ℚ G, mapRingHom G (algebraMap ℚ (AlgebraicClosure K)) Q =
      ∏ σ : K →ₐ[ℚ] AlgebraicClosure K, mapRingHom G σ.toRingHom J := by
  classical
  let _ := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let _ : IsAlgClosure ℚ (AlgebraicClosure K) := by constructor <;> infer_instance
  let _ := IsAlgClosure.isGalois ℚ (AlgebraicClosure K)
  let P := ∏ σ : K →ₐ[ℚ] AlgebraicClosure K, mapRingHom G σ.toRingHom J
  have h (τ : AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure K) :
      mapRingEquiv G τ.toRingEquiv P = P := by
    unfold P
    rw [map_prod]
    refine Fintype.prod_equiv ((AlgEquiv.refl : K ≃ₐ[ℚ] K).arrowCongr τ) _ _ ?_
    intro σ
    ext v
    rw [coeff_mapRingEquiv, coeff_mapRingHom, coeff_mapRingHom]
    rfl
  have hc (v : G) : ∃ c : ℚ, algebraMap ℚ (AlgebraicClosure K) c = P.coeff v := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (P.coeff v)).mpr
    intro τ
    have he := congrArg (fun X : AddMonoidAlgebra (AlgebraicClosure K) G => X.coeff v) (h τ)
    rw [coeff_mapRingEquiv] at he
    exact he
  choose c hc using hc
  have hs (v : G) (hv : c v ≠ 0) : v ∈ P.coeff.support := by
    rw [Finsupp.mem_support_iff, ← hc]
    simpa using hv
  refine ⟨ofCoeff (Finsupp.onFinset P.coeff.support c hs), ?_⟩
  ext v
  rw [coeff_mapRingHom]
  exact hc v

/-- The product of all conjugates, with multiplicities indexed by the embeddings of `K`. -/
def rationalNorm (J : AddMonoidAlgebra K G) : AddMonoidAlgebra ℚ G := Classical.choose (exists_rationalNorm J)

theorem rationalNorm_spec (J : AddMonoidAlgebra K G) :
    mapRingHom G (algebraMap ℚ (AlgebraicClosure K)) (rationalNorm J) =
      ∏ σ : K →ₐ[ℚ] AlgebraicClosure K, mapRingHom G σ.toRingHom J :=
  Classical.choose_spec (exists_rationalNorm J)

theorem rationalNorm_ne_zero {J : Laurent K n} (hJ : J ≠ 0) : rationalNorm J ≠ 0 := by
  intro he
  have h := rationalNorm_spec J
  rw [he, map_zero] at h
  refine (Finset.prod_ne_zero_iff.mpr ?_) h.symm
  intro σ _
  exact (map_ne_zero_iff _ (laurent_map_injective σ.toRingHom)).mpr hJ

theorem dvd_rationalNorm (J : Laurent K n) :
    J ∣ mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm J) := by
  apply (geometric_dvd_geometric_iff _ _).mp
  have he (Q : Laurent ℚ n) : geometric (mapRingHom (Vec n) (algebraMap ℚ K) Q) =
      mapRingHom (Vec n) (algebraMap ℚ (AlgebraicClosure K)) Q := by
    ext v
    rw [geometric_coeff, coeff_mapRingHom, coeff_mapRingHom,
      IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K)]
  let ι := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have hι : geometric J = mapRingHom (Vec n) ι.toRingHom J := by
    ext v
    rw [geometric_coeff, coeff_mapRingHom]
    rfl
  rw [he, rationalNorm_spec, hι]
  exact Finset.dvd_prod_of_mem
    (fun σ : K →ₐ[ℚ] AlgebraicClosure K => mapRingHom (Vec n) σ.toRingHom J)
    (Finset.mem_univ ι)

theorem rationalNorm_pull (U : Mat n) (J : Laurent K n) :
    pull U (rationalNorm J) = rationalNorm (pull U J) := by
  apply laurent_map_injective (algebraMap ℚ (AlgebraicClosure K))
  rw [laurent_map_pull, rationalNorm_spec, rationalNorm_spec, map_prod]
  simp only [laurent_map_pull]

theorem mirror_rationalNorm (J : Laurent K n) :
    mirror (rationalNorm J) = rationalNorm (mirror J) :=
  rationalNorm_pull (-1 : Mat n) J

theorem rationalNorm_mul (J H : AddMonoidAlgebra K G) :
    rationalNorm (J * H) = rationalNorm J * rationalNorm H := by
  apply laurent_map_injective (algebraMap ℚ (AlgebraicClosure K))
  rw [map_mul, rationalNorm_spec, rationalNorm_spec, rationalNorm_spec, ← Finset.prod_mul_distrib]
  simp only [map_mul]

end Schinzel
