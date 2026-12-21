module

public import Schinzel.NormRule

@[expose] public section

/-!
# A criterion in terms of coefficients and support

Suppose the equation is absolutely irreducible. A repeated factor of
its rational norm then comes from an embedding fixing every coefficient
ratio. An inverse conjugate sharing the factor would make the support
centrally symmetric. Both tests involve only the original equation.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra Matrix
open scoped Matrix

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F : Laurent K n}

private theorem geometric_norm (F : Laurent K n) :
    geometric (mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm F)) =
      ∏ σ : K →ₐ[ℚ] AlgebraicClosure K, mapRingHom (Vec n) σ.toRingHom F := by
  rw [← rationalNorm_spec]
  ext v
  rw [geometric_coeff, coeff_mapRingHom, coeff_mapRingHom,
    IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K)]

private theorem irreducible_conjugate (hf : Irreducible (geometric F))
    (σ : K →ₐ[ℚ] AlgebraicClosure K) :
    Irreducible (mapRingHom (Vec n) σ.toRingHom F) := by
  let _ := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let _ : IsAlgClosure ℚ (AlgebraicClosure K) := by constructor <;> infer_instance
  let _ := IsAlgClosure.isGalois ℚ (AlgebraicClosure K)
  let τ := AlgEquiv.ofBijective (σ.liftNormal (AlgebraicClosure K))
    (AlgHom.normal_bijective ℚ (AlgebraicClosure K) (AlgebraicClosure K) _)
  have he : mapRingHom (Vec n) σ.toRingHom F =
      mapRingEquiv (Vec n) τ.toRingEquiv (geometric F) := by
    ext v
    rw [coeff_mapRingEquiv, geometric_coeff, coeff_mapRingHom]
    exact (σ.liftNormal_commutes (AlgebraicClosure K) _).symm
  rw [he]
  exact (MulEquiv.irreducible_iff _).mpr hf

/-- A conjugate divisible by the original equation is a scalar multiple
of it, since the two supports coincide. -/
private theorem embedding_eq_of_dvd
    (hF : geometric F ≠ 0)
    (hr : Algebra.adjoin ℚ (Set.range fun p : Vec n × Vec n =>
      F.coeff p.1 / F.coeff p.2) = ⊤)
    (σ : K →ₐ[ℚ] AlgebraicClosure K)
    (hd : geometric F ∣ mapRingHom (Vec n) σ.toRingHom F) :
    σ = IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K) := by
  obtain ⟨Q,hQ⟩ := hd
  have hs : (geometric F * Q).coeff.support ⊆ (geometric F).coeff.support := by
    rw [← hQ]
    intro v hv
    simp only [Finsupp.mem_support_iff, geometric_coeff, coeff_mapRingHom,
      ne_eq, map_eq_zero] at hv ⊢
    exact hv
  obtain ⟨c,rfl⟩ := scalar_of_support_subset hF hs
  have hc : c ≠ 0 := by
    rintro rfl
    rw [AddMonoidAlgebra.single_zero, mul_zero] at hQ
    have hz := (map_eq_zero_iff _ (laurent_map_injective σ.toRingHom)).mp hQ
    exact hF ((geometric_eq_zero_iff F).mpr hz)
  have he (v : Vec n) : σ (F.coeff v) = algebraMap K (AlgebraicClosure K) (F.coeff v) * c := by
    have h := congrArg (fun P : Laurent (AlgebraicClosure K) n => P.coeff v) hQ
    rw [coeff_mapRingHom,coeff_mul_single_apply, neg_zero, add_zero, geometric_coeff] at h
    exact h
  apply AlgHom.ext_of_adjoin_eq_top hr
  rintro _ ⟨⟨v,w⟩,rfl⟩
  change σ (F.coeff v / F.coeff w) = algebraMap K (AlgebraicClosure K) (F.coeff v / F.coeff w)
  rw [map_div₀,map_div₀,he,he,mul_div_mul_right _ _ hc]

/-- An absolutely irreducible equation appears just once in its
absolute norm if the coefficient ratios generate the ground field. -/
theorem norm_simple_of_ratios (hf : Irreducible (geometric F))
    (hr : Algebra.adjoin ℚ (Set.range fun p : Vec n × Vec n =>
      F.coeff p.1 / F.coeff p.2) = ⊤) :
    ¬F ^ 2 ∣ mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm F) := by
  classical
  let _ := laurent_ufd (AlgebraicClosure K) n
  let ι := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have hι : mapRingHom (Vec n) ι.toRingHom F = geometric F := by
    ext v
    rw [geometric_coeff, coeff_mapRingHom]
    rfl
  intro hd
  rw [sq, ← geometric_dvd_geometric_iff, geometric_mul, geometric_norm,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ ι), hι] at hd
  have he := (mul_dvd_mul_iff_left hf.ne_zero).mp hd
  obtain ⟨σ,hσ,hfσ⟩ := (hf.prime.dvd_finsetProd_iff _).mp he
  exact (Finset.mem_erase.mp hσ).1 (embedding_eq_of_dvd hf.ne_zero hr σ hfσ)

/-- A common factor with the inverted norm comes from a single embedding. -/
theorem exists_reflected_embedding (hf : Irreducible (geometric F))
    (hd : F ∣ mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm (mirror F))) :
    ∃ σ : K →ₐ[ℚ] AlgebraicClosure K,
      Associated (geometric F) (mapRingHom (Vec n) σ.toRingHom (mirror F)) := by
  let _ := laurent_ufd (AlgebraicClosure K) n
  rw [← geometric_dvd_geometric_iff, geometric_norm] at hd
  obtain ⟨σ,_,hσ⟩ := (hf.prime.dvd_finsetProd_iff _).mp hd
  have hi : Irreducible (mapRingHom (Vec n) σ.toRingHom (mirror F)) := by
    rw [mirror, laurent_map_pull]
    exact irreducible_mirror (irreducible_conjugate hf σ)
  exact ⟨σ, dvd_dvd_iff_associated.mp ⟨hσ, hf.dvd_symm hi hσ⟩⟩

/-- A common component with a reflected conjugate would pair each
exponent v with an exponent d - v for one fixed d. -/
theorem norm_nonreciprocal_of_support (hf : Irreducible (geometric F))
    (hs : ∀ d : Vec n, ∃ v ∈ F.coeff.support, d - v ∉ F.coeff.support) :
    ¬F ∣ mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm (mirror F)) := by
  intro hd
  obtain ⟨σ,hσ⟩ := exists_reflected_embedding hf hd
  obtain ⟨d,c,hc,he⟩ := associated_single hσ
  obtain ⟨v,hv,hn⟩ := hs (-d)
  have hw : d + v ∈ (mirror F).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have he' := congrArg (fun P : Laurent (AlgebraicClosure K) n => P.coeff (d + v)) he
    rw [coeff_mapRingHom, hz, map_zero, coeff_single_mul_apply, neg_add_cancel_left,
      geometric_coeff] at he'
    exact mul_ne_zero hc ((map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr
      (Finsupp.mem_support_iff.mp hv)) he'.symm
  change d + v ∈ (mapDomain (-1 : Mat n).vecMulLinear.toAddMonoidHom F).coeff.support at hw
  rw [coeff_mapDomain] at hw
  obtain ⟨w,hw',he'⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  change w ᵥ* (-1 : Mat n) = d + v at he'
  rw [vecMul_neg,vecMul_one] at he'
  apply hn
  rwa [sub_eq_add_neg, ← neg_add, ← he', neg_neg]

theorem NormDisjoint.of_geometric (hf : Irreducible (geometric F))
    (hr : Algebra.adjoin ℚ (Set.range fun p : Vec n × Vec n =>
      F.coeff p.1 / F.coeff p.2) = ⊤)
    (hs : ∀ d : Vec n, ∃ v ∈ F.coeff.support, d - v ∉ F.coeff.support) :
    NormDisjoint F :=
  ⟨norm_simple_of_ratios hf hr, norm_nonreciprocal_of_support hf hs⟩

/-- Absolute irreducibility implies irreducibility over the ground field. -/
theorem irreducible_of_geometric (hf : Irreducible (geometric F)) : Irreducible F := by
  refine ⟨fun hu => hf.not_isUnit ((isUnit_geometric_iff F).mpr hu), ?_⟩
  intro A B he
  have he' := congrArg geometric he
  rw [geometric_mul] at he'
  exact (hf.isUnit_or_isUnit he').imp (isUnit_geometric_iff A).mp (isUnit_geometric_iff B).mp

/-- Theorem A for absolutely irreducible plane equations with
asymmetric support and coefficient ratios generating the number field. -/
theorem theoremA_plane_of_ratios {P : Laurent K 2}
    (hp : Irreducible (geometric P)) (hf : FullRank P)
    (hr : Algebra.adjoin ℚ (Set.range fun p : Vec 2 × Vec 2 =>
      P.coeff p.1 / P.coeff p.2) = ⊤)
    (hs : ∀ d : Vec 2, ∃ v ∈ P.coeff.support, d - v ∉ P.coeff.support) :
    Conclusion P := by
  have hi := irreducible_of_geometric hp
  exact theoremA_plane_normDisjoint hi (hf.nonTorsion le_rfl hi)
    (NormDisjoint.of_geometric hp hr hs)

end Schinzel
