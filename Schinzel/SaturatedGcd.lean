module

public import Schinzel.Saturate
public import Schinzel.ProjectedGcd

@[expose] public section

/-!
# Content of the direction after passing to the difference lattice

In a basis of the support differences, every projected coordinate is
an integral combination of projected differences, and conversely.
Their two gcds therefore agree. The argument uses the whole support,
including exponents in the interior of the Newton polytope.
-/

namespace Schinzel
open Matrix AddMonoidAlgebra
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ} {J Q : Laurent K n} {B : Mat n}

theorem SaturatedSupport.fullRank (hq : SaturatedSupport Q) : FullRank Q := by
  intro ℓ hℓ
  by_contra! h
  apply hℓ
  apply AddMonoidHom.ext
  intro v
  change ℓ v = 0
  have hv : v ∈ supportDifferences Q := by rw [(saturatedSupport_iff Q).mp hq]; trivial
  unfold supportDifferences at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,z,hz,rfl⟩ := hx
    rw [map_sub,h y hy z hz,sub_self]
  | zero => exact map_zero _
  | add _ _ _ _ h₁ h₂ => rw [map_add,h₁,h₂,add_zero]
  | smul k _ _ ih => rw [map_zsmul,ih,smul_zero]

/-- A nonsingular monomial substitution preserves every exponent in
the support. Its row map takes the difference lattice onto the new one. -/
theorem supportDifferences_eq_of_associated_pull (hb : B.det ≠ 0)
    (ha : Associated J (pull B Q)) :
    supportDifferences J = (supportDifferences Q).map B.vecMulLinear := by
  obtain ⟨d,c,hc,he⟩ := associated_single ha.symm
  have hs (v) (hv : v ∈ Q.coeff.support) : d + B.vecMulLinear v ∈ J.coeff.support := by
    rw [Finsupp.mem_support_iff,he,coeff_single_mul_apply,neg_add_cancel_left]
    apply mul_ne_zero hc
    let f := B.vecMulLinear.toAddMonoidHom
    change Q.coeff.mapDomain f (f v) ≠ 0
    rw [Finsupp.mapDomain_apply_of_injective (exponent_injective hb)]
    exact Finsupp.mem_support_iff.mp hv
  refine le_antisymm (supportDifferences_le_of_associated_pull ha) ?_
  rintro _ ⟨v,hv,rfl⟩
  unfold supportDifferences at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,z,hz,rfl⟩ := hx
    rw [map_sub]
    exact Submodule.subset_span ⟨_,hs y hy,_,hs z hz,add_sub_add_left_eq_sub ..⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul k _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ k ih

theorem projectedGcd_dvd_support {v : Vec n} (hv : v ∈ supportDifferences J) (a : Vec n) :
    (projectedGcd J.coeff.support a : ℤ) ∣ line a v := by
  unfold supportDifferences at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,z,hz,rfl⟩ := hx
    rw [map_sub]
    exact projectedGcd_dvd_diff hy hz
  | zero => rw [map_zero]; exact dvd_zero _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact dvd_add h₁ h₂
  | smul _ _ _ ih => rw [map_zsmul, smul_eq_mul]; exact dvd_mul_of_dvd_right ih _

theorem projectedGcd_eq_coordGcd (hb : B.vecMulLinear.range = supportDifferences J)
    (a : Vec n) : projectedGcd J.coeff.support a = coordGcd (B *ᵥ a) := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro i _
    have hm : B.vecMulLinear (Pi.single i 1) ∈ supportDifferences J := by
      rw [← hb]
      exact LinearMap.mem_range_self _ _
    have hd := projectedGcd_dvd_support hm a
    change (projectedGcd J.coeff.support a : ℤ) ∣ (Pi.single i 1 ᵥ* B) ⬝ᵥ a at hd
    rw [← dotProduct_mulVec,single_dotProduct,one_mul] at hd
    exact Int.natCast_dvd.mp hd
  · apply Finset.dvd_gcd
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have hm : x - y ∈ B.vecMulLinear.range := by
      rw [hb]
      exact Submodule.subset_span ⟨x,hx,y,hy,rfl⟩
    obtain ⟨v,hv⟩ := hm
    apply Int.natCast_dvd.mp
    change (coordGcd (B *ᵥ a) : ℤ) ∣ line a x - line a y
    rw [← map_sub, ← hv]
    change (coordGcd (B *ᵥ a) : ℤ) ∣ (v ᵥ* B) ⬝ᵥ a
    rw [← dotProduct_mulVec]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (coordGcd_dvd (B *ᵥ a) i) (v i)

/-- This content is independent of the basis used to saturate the support. -/
theorem SaturatedSupport.coordGcd (hq : SaturatedSupport Q) (hb : B.det ≠ 0)
    (ha : Associated J (pull B Q)) (a : Vec n) :
    Schinzel.coordGcd (B *ᵥ a) = projectedGcd J.coeff.support a := by
  symm
  apply projectedGcd_eq_coordGcd
  rw [supportDifferences_eq_of_associated_pull hb ha, (saturatedSupport_iff Q).mp hq,
    Submodule.map_top]

theorem SaturatedSupport.projectedGcd_eq (hq : SaturatedSupport Q) (a : Vec n) :
    projectedGcd Q.coeff.support a = Schinzel.coordGcd a := by
  have h := hq.coordGcd (B := 1) (J := Q) (by simp) (by rw [pull_one]) a
  simpa only [one_mulVec] using h.symm

end Schinzel
