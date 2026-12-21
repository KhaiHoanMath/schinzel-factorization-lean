module

public import Schinzel.FibreSections
public import Schinzel.ChartLift

@[expose] public section

/-!
# Restriction to a plane over K(x)

The first column indexes the Laurent variable, the second the
coefficient field. Both monomial shifts therefore become units.
-/
noncomputable section
namespace Schinzel
open Polynomial Matrix
open scoped Matrix
variable {K : Type*} [Field K] {n s : ℕ}

def innerFraction : Laurent K 1 →+* FractionRing K[X] :=
  (IsLocalization.lift (M := Submonoid.powers (X : K[X]))
    (g := algebraMap K[X] (FractionRing K[X])) (S := LaurentPolynomial K) (by
      rintro ⟨_, i, rfl⟩
      exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (pow_ne_zero _ X_ne_zero)))).comp RankOne.collapse.toRingHom

@[simp] theorem innerFraction_coverCoefficient (p : K[X]) :
    innerFraction (coverCoefficient p) = algebraMap K[X] (FractionRing K[X]) p := by
  have h : RankOne.collapse.toRingHom (coverCoefficient p) = p.toLaurent :=
    RankOne.collapse.apply_symm_apply _
  rw [innerFraction, RingHom.comp_apply, h]
  rw [← LaurentPolynomial.algebraMap_eq_toLaurent, IsLocalization.lift_eq]

def genericFibre : Laurent K 2 →+* LaurentPolynomial (FractionRing K[X]) :=
  (AddMonoidAlgebra.mapRingHom ℤ innerFraction).comp laurentTower.toRingHom

theorem genericFibre_eq (F : Polynomial (K[X])) :
    genericFibre (bivariateLaurent F) =
      (F.map (algebraMap K[X] (FractionRing K[X]))).toLaurent := by
  change AddMonoidAlgebra.mapRingHom ℤ innerFraction
    (laurentTower (laurentTower.symm ((F.map coverCoefficient).toLaurent))) = _
  rw [RingEquiv.apply_symm_apply]
  induction F using Polynomial.induction_on' with
  | add _ _ hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq,
      Polynomial.map_add, map_add]
  | monomial k c =>
    rw [map_monomial, map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
      innerFraction_coverCoefficient]

theorem genericFibre_irreducible_iff {F : Polynomial (K[X])} (h0 : F.coeff 0 ≠ 0) :
    Irreducible (genericFibre (bivariateLaurent F)) ↔
      Irreducible (F.map (algebraMap K[X] (FractionRing K[X]))) := by
  rw [genericFibre_eq, RankOne.toLaurent_irreducible_iff]
  rw [coeff_map]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr h0

def planeColumns (c r : Vec n) : Rect n 2 := Matrix.of fun i => ![c i, r i]

theorem planeColumns_direction (B : ℕ) (c r : Vec n) :
    planeColumns c r *ᵥ ![(B:ℤ),1] = r + (B:ℤ) • c := by
  funext i
  simp [planeColumns, mulVec, dotProduct, Fin.sum_univ_two, add_comm, mul_comm]

theorem chartPull_mul (V : Rect n s) {t : ℕ} (W : Rect s t) (P : Laurent K n) :
    chartPull (V * W) P = chartPull W (chartPull V P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single v r => simp only [chartPull_single, vecMul_vecMul]

theorem planeColumns_cyclic (c r : Vec n) (a q : ℕ) :
    planeColumns c r * cyclicMatrix a q =
      planeColumns ((q:ℤ) • c) (r + (a:ℤ) • c) := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply, planeColumns, cyclicMatrix, Fin.sum_univ_two,
    mul_comm, add_comm]

theorem chartPull_cyclic (P : Laurent K n) (c r : Vec n) (a q : ℕ) :
    pull (cyclicMatrix a q) (chartPull (planeColumns c r) P) =
      chartPull (planeColumns ((q:ℤ) • c) (r + (a:ℤ) • c)) P := by
  rw [← planeColumns_cyclic, chartPull_mul]; rfl

theorem irreducible_cover_of_columns {P : Laurent K n} {F : Polynomial (K[X])}
    {c r : Vec n} {a q : ℕ} (hq : 0 < q) (h0 : F.coeff 0 ≠ 0)
    (ha : Associated (bivariateLaurent F) (chartPull (planeColumns c r) P))
    (hi : Irreducible (genericFibre (chartPull
      (planeColumns ((q:ℤ) • c) (r + (a:ℤ) • c)) P))) :
    Irreducible ((coverPoly a q F).map (algebraMap K[X] (FractionRing K[X]))) := by
  have hc : (coverPoly a q F).coeff 0 ≠ 0 := by simpa [coverPoly_coeff a hq] using h0
  rw [← genericFibre_irreducible_iff hc, bivariateLaurent_coverPoly]
  rw [← chartPull_cyclic] at hi
  exact ((ha.map (pull (cyclicMatrix a q))).map genericFibre).symm.irreducible hi

theorem planeColumns_spec {P : Laurent K n} {F : Polynomial (K[X])}
    {c r : Vec n} (B : ℕ)
    (ha : Associated (bivariateLaurent F) (chartPull (planeColumns c r) P)) :
    Associated (planeSpecialize B F).toLaurent (spec (r + (B:ℤ) • c) P) := by
  have he := ha.map (spec ![(B:ℤ),1])
  rwa [spec_bivariateLaurent, spec_chartPull, planeColumns_direction] at he

end Schinzel
