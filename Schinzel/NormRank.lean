module

public import Schinzel.AbsoluteOrbit

@[expose] public section

/-!
# Affine rank of the rational norm

For a fixed weight, select an exposed maximizer in the first factor.
Use a form exposing this point to break ties among the maximizers in
the second factor. The sum of the two chosen exponents cannot cancel in
the product. Applying this at both ends shows that multiplication by a
nonzero Laurent polynomial preserves full affine rank.
-/

namespace Schinzel
open AddMonoidAlgebra

variable {K : Type*} [Field K] {n : ℕ} {F G : Laurent K n}

private theorem product_max (hf : F ≠ 0) (hg : G ≠ 0) (ℓ : Vec n →+ ℤ) :
    ∃ z ∈ (F * G).coeff.support, ∀ v ∈ F.coeff.support, ∀ w ∈ G.coeff.support,
      ℓ v + ℓ w ≤ ℓ z := by
  have hF : F.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    fun he => hf (coeff_injective (he.trans coeff_zero.symm))
  have hG : G.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    fun he => hg (coeff_injective (he.trans coeff_zero.symm))
  obtain ⟨x,⟨hx,u,hu⟩,hmax⟩ := Smith.vertex_max hF ℓ
  obtain ⟨y₀,hy₀,hymax⟩ := G.coeff.support.exists_max_image ℓ hG
  let S := G.coeff.support.filter (fun y => ℓ y = ℓ y₀)
  obtain ⟨y,hy,huy⟩ := S.exists_max_image u ⟨y₀,Finset.mem_filter.mpr ⟨hy₀,rfl⟩⟩
  obtain ⟨hy',he⟩ := Finset.mem_filter.mp hy
  have hunique : UniqueAdd F.coeff.support G.coeff.support x y := by
    intro v w hv hw hvw
    have h₁ := congrArg ℓ hvw
    rw [map_add,map_add] at h₁
    have hw' : w ∈ S := Finset.mem_filter.mpr ⟨hw,by
      have := hmax v hv
      have := hymax w hw
      omega⟩
    have hv' : v = x := by
      by_contra hne
      have hlt := add_lt_add_of_lt_of_le (hu v hv hne) (huy w hw')
      rw [← map_add, ← map_add,hvw] at hlt
      exact lt_irrefl _ hlt
    exact ⟨hv', add_left_cancel (hv' ▸ hvw)⟩
  refine ⟨x+y,Finsupp.mem_support_iff.mpr ?_,fun v hv w hw => ?_⟩
  · rw [coeff_mul_add_of_uniqueAdd hunique]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hx) (Finsupp.mem_support_iff.mp hy')
  · rw [map_add,he]
    exact add_le_add (hmax v hv) (hymax w hw)

/-- The affine rank of a product is at least that of each factor. -/
theorem FullRank.mul (hr : FullRank F) (hf : F ≠ 0) (hg : G ≠ 0) : FullRank (F * G) := by
  intro ℓ hℓ
  obtain ⟨x,hx,y,hy,hne⟩ := hr ℓ hℓ
  obtain ⟨w,hw⟩ := Finsupp.support_nonempty_iff.mpr
    (show G.coeff ≠ 0 from fun he => hg (coeff_injective (he.trans coeff_zero.symm)))
  obtain ⟨p,hp,hmax⟩ := product_max hf hg ℓ
  obtain ⟨q,hq,hmin⟩ := product_max hf hg (-ℓ)
  refine ⟨p,hp,q,hq,fun he => hne ?_⟩
  have same (v) (hv : v ∈ F.coeff.support) : ℓ v + ℓ w = ℓ p := by
    have hl := hmin v hv w hw
    change -ℓ v + -ℓ w ≤ -ℓ q at hl
    have hu := hmax v hv w hw
    omega
  exact add_right_cancel ((same x hx).trans (same y hy).symm)

/-- Full rank passes from a divisor to a nonzero multiple. -/
theorem FullRank.of_dvd (hr : FullRank F) (hd : F ∣ G) (hg : G ≠ 0) : FullRank G := by
  obtain ⟨Q,rfl⟩ := hd
  exact hr.mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)

/-- The absolute norm retains full rank over the rationals. -/
theorem FullRank.rationalNorm [NumberField K] (hr : FullRank F) (hf : F ≠ 0) :
    FullRank (Schinzel.rationalNorm F) := by
  have hne := (map_ne_zero_iff _ (laurent_map_injective (G := Vec n)
    (algebraMap ℚ K))).mpr (rationalNorm_ne_zero hf)
  have h := hr.of_dvd (dvd_rationalNorm F) hne
  have hs (P : Laurent ℚ n) : (mapRingHom (Vec n) (algebraMap ℚ K) P).coeff.support =
      P.coeff.support := by
    ext v
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,coeff_mapRingHom]
    exact map_ne_zero_iff _ (algebraMap ℚ K).injective
  simpa only [FullRank,hs] using h

end Schinzel
