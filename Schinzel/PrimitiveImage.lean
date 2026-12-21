module

public import Schinzel.BoxLower
public import Schinzel.BoxUpper
public import Schinzel.TransferRelations

@[expose] public section

/-!
# The image of a box in a primitive direction

Bézout gives an exponent of weight one. Its first multiples provide every
element of the usual power basis of the quotient by the specialized factor.
-/

namespace Schinzel
open AddMonoidAlgebra
open scoped Polynomial Matrix

variable {K : Type*} [Field K] {n : ℕ} {a : Vec n}

/-- The gcd of the coordinates is attained as a weight. -/
theorem exists_line_coordGcd (a : Vec n) : ∃ w : Vec n, line a w = (coordGcd a : ℤ) := by
  have hd : (Finset.univ.gcd a).natAbs ∣ (coordGcd a : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact Finset.dvd_gcd fun i hi => Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd hi)
  obtain ⟨c,hc⟩ := Int.natAbs_dvd_natAbs.mp hd
  obtain ⟨v,hv⟩ := Finset.gcd_eq_sum_mul Finset.univ a
  refine ⟨c • v, ?_⟩
  rw [map_zsmul, smul_eq_mul, hc, mul_comm c]
  change (v ⬝ᵥ a) * c = _
  rw [dotProduct_comm]
  exact congrArg (· * c) hv.symm

/-- The entire quotient is the image of one finite box. Irreducibility of
the polynomial is unnecessary for this assertion. -/
theorem primitive_image_top (ha : coordGcd a = 1) {p : K[X]} (hp : p.coeff 0 ≠ 0) :
    ∃ B : ℕ, (window K n B).map (lineEvalPoly a p hp).toLinearMap = ⊤ := by
  obtain ⟨w,hw⟩ := exists_line_coordGcd a
  rw [ha, Int.natCast_one] at hw
  have hne : p ≠ 0 := by rintro rfl; simp at hp
  let b := AdjoinRoot.powerBasis hne
  let v (i : Fin b.dim) := (i.val : ℤ) • w
  let B := Finset.univ.sup fun i => radius (v i)
  have hv (i : Fin b.dim) : inBox B (v i) := fun j =>
    (inBox_radius (v i) j).trans (Finset.le_sup (f := fun i => radius (v i)) (Finset.mem_univ i))
  refine ⟨B, eq_top_iff.mpr ?_⟩
  rw [← b.basis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine Submodule.mem_map.mpr ⟨single (v i) 1, single_mem_window (hv i) 1, ?_⟩
  change lineEvalPoly a p hp (single (v i) 1) = b.basis i
  rw [lineEvalPoly_monomial, b.basis_eq_pow]
  have he : v i ⬝ᵥ a = (i.val : ℤ) := by
    change line a ((i.val : ℤ) • w) = _
    rw [map_zsmul, hw, smul_eq_mul, mul_one]
  rw [he, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- In a primitive direction the image dimension eventually reaches the
degree of the irreducible polynomial. -/
theorem primitive_image (ha : coordGcd a = 1) {p : K[X]} [hi : Fact (Irreducible p)]
    (hp : p.coeff 0 ≠ 0) : ∃ B : ℕ, p.natDegree ≤ imageDim (lineEvalPoly a p hp) B := by
  obtain ⟨B,hB⟩ := primitive_image_top ha hp
  refine ⟨B, ?_⟩
  rw [imageDim, hB, finrank_top, (AdjoinRoot.powerBasis hi.out.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim]

end Schinzel
