module

public import Schinzel.ToricLiftPolynomial

@[expose] public section

/-!
# Pulling back the ordinary fibre equation

The same change of monomials works both for square power maps of
the base and for restriction to a single column.
-/

noncomputable section
namespace Schinzel.Toric

open Polynomial Matrix AddMonoidAlgebra

variable {K : Type*} [Field K] {s b : ℕ} {d a : Vec s} {F : Laurent K s}

def prepend (d : Vec s) (U : Rect s b) : Rect s (b+1) :=
  Matrix.of fun i => Fin.cons (d i) (U i)

private theorem split_prepend (d v : Vec s) (U : Rect s b) :
    unconsVec b (v ᵥ* prepend d U) = (line d v,v ᵥ* U) := by
  apply Prod.ext
  · change (v ᵥ* prepend d U) 0 = dotProduct v d
    simp [vecMul,prepend]
  · ext j
    change (v ᵥ* prepend d U) j.succ = (v ᵥ* U) j
    simp [vecMul,prepend]

theorem fibrePolynomial_pull (hmin : ∀ v ∈ F.coeff.support, 0 ≤ line d (v-a))
    (U : Rect s b) :
    laurentTower (chartPull (prepend d U) (F * AddMonoidAlgebra.single (-a) 1)) =
      ((fibrePolynomial F d a).map (chartPull U)).toLaurent := by
  have hsum : F = ∑ v ∈ F.coeff.support, single v (F.coeff v) := (sum_coeff_single F).symm
  conv => lhs; rw [hsum, Finset.sum_mul, map_sum, map_sum]
  rw [fibrePolynomial,Polynomial.map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [single_mul_single, mul_one, ← sub_eq_add_neg, chartPull_single,
    laurentTower, RingEquiv.trans_apply, mapDomainRingEquiv_single,
    split_prepend, curryRingEquiv_single,
    Polynomial.map_monomial, chartPull_single, Polynomial.toLaurent_C_mul_T,
    ← LaurentPolynomial.single_eq_C_mul_T, Int.natAbs_of_nonneg (hmin v hv)]

theorem fibrePolynomial_powers (hmin : ∀ v ∈ F.coeff.support, 0 ≤ line d (v-a))
    (h0 : (fibrePolynomial F d a).coeff 0 ≠ 0)
    (hd : 0 < (fibrePolynomial F d a).natDegree)
    (hstable : ∀ U : Mat s, U.det ≠ 0 → Irreducible (pull U F))
    (e : ℕ) (he : 0 < e) :
    Irreducible ((fibrePolynomial F d a).map (powerField K s e)) := by
  have hs : StableAlong F 0 := fun U hu _ => hstable U hu
  have hdet := scale_det s he.ne'
  have hi := hs.fibre (d := d) (r := 0) (b := 0) (by simp)
    (scale s e) hdet (Submodule.zero_mem _)
  rw [powerField,← Polynomial.map_map]
  apply field_irreducible
  · change Irreducible (((fibrePolynomial F d a).map (chartPull (scale s e))).toLaurent)
    rw [← fibrePolynomial_pull hmin, MulEquiv.irreducible_iff, map_mul]
    exact (irreducible_mul_isUnit
      ((monomial_unit (-a) (one_ne_zero (α := K))).map _)).mpr hi
  · rw [Polynomial.coeff_map]
    exact pull_ne_zero hdet h0
  · rwa [natDegree_map_eq_of_injective (pull_injective hdet)]

private theorem map_innerFraction (p : Polynomial (Laurent K 1)) :
    AddMonoidAlgebra.mapRingHom ℤ innerFraction p.toLaurent = (p.map innerFraction).toLaurent := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial k c =>
    rw [Polynomial.map_monomial, Polynomial.toLaurent_C_mul_T, Polynomial.toLaurent_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.mapRingHom_single]

theorem fibrePolynomial_line (hmin : ∀ v ∈ F.coeff.support, 0 ≤ line d (v-a))
    (r : Vec s) :
    genericFibre (chartPull (planeColumns d r) (F * AddMonoidAlgebra.single (-a) 1)) =
      ((fibrePolynomial F d a).map (lineField r)).toLaurent := by
  have he : planeColumns d r = prepend d (lineMatrix r) := by
    ext i j
    fin_cases j <;> rfl
  rw [he]
  rw [genericFibre, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    fibrePolynomial_pull hmin, map_innerFraction, Polynomial.map_map]
  rfl

end Schinzel.Toric
