module

public import Schinzel.ToricSurfaceInputs

@[expose] public section

/-!
# Specialization of the discriminant to a surface

A nonnegative chart preserves the two opposite extreme exponents of
an ordered support whenever the images remain distinct. We only need
that the surviving support is ordered. Monicity makes the derivative
resultant commute with restriction even for rectangular charts.
-/

namespace Schinzel.Toric
open Polynomial Matrix

variable {K : Type*} [Field K] {s t D j : ℕ} {U : Rect s t}
    {p : Polynomial (Laurent K s)} {Δ : Laurent K s}

theorem Ordered.chart (h : Ordered Δ) (hu : ∀ i k, 0 ≤ U i k) : Ordered (chartPull U Δ) := by
  have hpre (x : Vec t) (hx : x ∈ (chartPull U Δ).coeff.support) :
      ∃ v ∈ Δ.coeff.support, v ᵥ* U = x := by
    change x ∈ (Δ.coeff.mapDomain U.vecMulLinear.toAddMonoidHom).support at hx
    exact Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  have hmono {x y : Vec s} (hle : x ≤ y) : x ᵥ* U ≤ y ᵥ* U := by
    intro i
    simp only [vecMul,dotProduct]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hle k) (hu k i)
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := hpre x hx
  obtain ⟨w,hw,rfl⟩ := hpre y hy
  exact (h v hv w hw).imp hmono hmono

theorem branch_chart [CharZero K] (hm : p.Monic) (U : Rect s t) :
    branch (p.map (chartPull U)) = chartPull U (branch p) := by
  let _ := charZero_of_injective_algebraMap (algebraMap K (Laurent K s)).injective
  let _ := charZero_of_injective_algebraMap (algebraMap K (Laurent K t)).injective
  unfold branch
  rw [natDegree_derivative, natDegree_derivative p, hm.natDegree_map, derivative_map,
    resultant_map_map]

theorem branch_power_chart [CharZero K] (hm : p.Monic) (U : Rect s t) (hj : 0 < j) :
    branch ((p.map (chartPull U)).map (pull (scale t j))) =
      chartPull U (branch (p.map (pull (scale s j)))) := by
  rw [branch_pull _ (scale_det _ hj.ne'), branch_pull _ (scale_det _ hj.ne'),branch_chart hm]
  change chartPull (scale t j) (chartPull U (branch p)) =
    chartPull U (chartPull (scale s j) (branch p))
  rw [← chartPull_mul, ← chartPull_mul, scale, scale, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem lineField_chart (p : Polynomial (Laurent K s)) (U : Rect s t) (r : Vec t) :
    (p.map (chartPull U)).map (lineField r) = p.map (lineField (U *ᵥ r)) := by
  have hM : U * lineMatrix r = lineMatrix (U *ᵥ r) := by
    ext i k
    rfl
  have he : (lineField r).comp (chartPull U) = (lineField (U *ᵥ r) :
      Laurent K s →+* _) := by
    apply RingHom.ext
    intro x
    simp only [lineField,RingHom.comp_apply,← chartPull_mul,hM]
  rw [Polynomial.map_map,he]

theorem window_scalar_cover (h : Δ ∈ window K s D) (hj : j ≤ D) :
    pull (scale s j) Δ ∈ window K s (D^2) := by
  apply mem_window.mpr
  intro x hx i
  change x ∈ (Δ.coeff.mapDomain (scale s j).vecMulLinear.toAddMonoidHom).support at hx
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  change v ᵥ* scale s j = x at he
  rw [← he,scale,vecMul_smul,vecMul_one,Pi.smul_apply,smul_eq_mul,Int.natAbs_mul,
    Int.natAbs_natCast,pow_two]
  exact Nat.mul_le_mul hj (mem_window.mp h v hv i)

end Schinzel.Toric
