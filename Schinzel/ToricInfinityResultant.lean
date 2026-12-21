module

public import Schinzel.ToricInfinityModel

@[expose] public section

/-!
# The derivative resultant at infinity

Compute the resultant first over the rational function field in v.
Its covariance under scaling contributes exactly Md(d-1) to the
v-exponent. The coefficientwise reversal gives a polynomial identity,
so the order and the unit can be read off in the completed local ring.
-/

noncomputable section
namespace Schinzel.Toric.Infinity
open Polynomial

private theorem resultant_map_monic {R S : Type*}
    [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S] [CharZero S]
    {p : R[X]} (hp : p.Monic) (φ : R →+* S) :
    φ (p.resultant p.derivative) = (p.map φ).resultant (derivative (p.map φ)) := by
  rw [natDegree_derivative,natDegree_derivative,hp.natDegree_map,
    derivative_map,resultant_map_map]

private theorem resultant_scale {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : R[X]) (m : R) :
    (p.scaleRoots m).resultant (p.scaleRoots m).derivative =
      m^(p.natDegree * (p.natDegree-1)) * p.resultant p.derivative := by
  have h : (p.scaleRoots m).derivative = p.derivative.scaleRoots m := by
    ext i
    rw [coeff_derivative,coeff_scaleRoots,coeff_scaleRoots,coeff_derivative,natDegree_derivative]
    rw [show p.natDegree - (i+1) = p.natDegree - 1 - i by omega]
    rw [mul_right_comm]
  rw [h,resultant_scaleRoots,natDegree_derivative]

variable {K : Type*} [Field K] [CharZero K]
    {P : Polynomial (Polynomial (K[X]))} {M b : ℕ}

theorem model_resultant (hm : P.Monic) (hd : 2 ≤ P.natDegree)
    (hM : Bounded P M) (hb : b ≤ M)
    (hD : ∀ j, ((P.resultant P.derivative).coeff j).natDegree ≤ b) :
    (model P M).resultant (model P M).derivative =
      rev (P.resultant P.derivative) b *
        C X ^ (M * (P.natDegree * (P.natDegree-1)) - b) := by
  let φ := algebraMap K[X] (FractionRing K[X])
  let ψ := eval₂RingHom (φ.comp C) (φ X)⁻¹
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  have hc (c : K) : ψ (C c) = φ (C c) := by
    rw [show ψ = _ from rfl,coe_eval₂RingHom,eval₂_C]
    rfl
  have he : ψ X = (φ X)⁻¹ := eval₂_X _ _
  have hx : (ψ X)⁻¹ = φ X := by rw [he,inv_inv]
  have hn : ψ X ≠ 0 := he.symm ▸ inv_ne_zero ((map_ne_zero_iff _ hi).mpr X_ne_zero)
  have hle : b ≤ M * (P.natDegree * (P.natDegree - 1)) :=
    hb.trans (Nat.le_mul_of_pos_right M (Nat.mul_pos (by omega) (by omega)))
  apply Polynomial.map_injective φ hi
  rw [← coe_mapRingHom,resultant_map_monic (model_monic_degree hm M).1,
    model_map hm hM φ ψ hc hx hn,resultant_scale,
    ← resultant_map_monic hm,hm.natDegree_map,coe_mapRingHom,coe_mapRingHom,Polynomial.map_mul,
    rev_map hD φ ψ hc hx hn,Polynomial.map_pow,map_C,← pow_mul,
    mul_assoc,← pow_add,Nat.add_sub_of_le hle,mul_comm]

theorem model_at_zero (hm : P.Monic) (hd : 2 ≤ P.natDegree)
    (hM : Bounded P M) (hb : b ≤ M)
    (hD : ∀ j, ((P.resultant P.derivative).coeff j).natDegree ≤ b)
    (hu : IsUnit (atReciprocal (P.resultant P.derivative) b)) :
    ∃ (a : ℕ) (u : MvPowerSeries (Option Unit) K), IsUnit u ∧
      localSeries (RingHom.id K) ((model P M).resultant (model P M).derivative) =
        MvPowerSeries.monomial (seriesIndex a 0) 1 * u := by
  let a := M * (P.natDegree * (P.natDegree - 1)) - b
  have he : seriesIndex a 0 = Finsupp.single (some ()) a := by
    ext s
    cases s <;> simp [seriesIndex]
  refine ⟨a,_,hu,?_⟩
  rw [model_resultant hm hd hM hb hD,map_mul,localSeries_rev hD,map_pow,
    localSeries_C_X,MvPowerSeries.X_pow_eq,he,mul_comm]

end Schinzel.Toric.Infinity
