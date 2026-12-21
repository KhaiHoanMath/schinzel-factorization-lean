module

public import Schinzel.ToricAJReciprocal
public import Schinzel.ToricAJZero

@[expose] public section

/-!
# Splitting at infinity by change of variable

One integer M clears the poles of the roots at infinity. After
inverting the longitudinal coordinate, the integral splitting for the
rescaled polynomial gives a bound that does not depend on the index
of the transverse coefficient.
-/

namespace Schinzel.Toric
open Polynomial
universe u

variable {K : Type u} [Field K] {P Q : Polynomial (Polynomial (K[X]))}

theorem SplitAtZero.reciprocal {M : ℕ} (h : SplitAtZero Q)
    (he : ∀ (E : Type u) [Field E] (φ ψ : FractionRing K[X] →+* E),
      (∀ c : K, ψ (algebraMap K[X] _ (C c)) = φ (algebraMap K[X] _ (C c))) →
      Toric.reciprocal ψ = φ (algebraMap K[X] _ X) →
      graphPoly Q φ = (graphPoly P ψ).scaleRoots (PowerSeries.C (Toric.reciprocal ψ ^ M))) :
    SplitAtInfinity P := by
  obtain ⟨E,_,φ,R,hp,hs,hr⟩ := h
  obtain ⟨ψ,hψ,hc,hv⟩ := reciprocal_embedding φ R hp
  have hq := he E φ ψ hc hv
  have hn := pow_ne_zero M (reciprocal_ne_zero ψ)
  refine ⟨E,_,ψ,R,hψ,?_,M,?_⟩
  · have hs' := hs.scaleRoots (PowerSeries.C ((Toric.reciprocal ψ ^ M)⁻¹))
    rwa [hq,← scaleRoots_mul,← _root_.map_mul,mul_inv_cancel₀ hn,_root_.map_one,
      scaleRoots_one] at hs'
  · intro x hx i
    have hz : (graphPoly Q φ).IsRoot (PowerSeries.C (Toric.reciprocal ψ ^ M) * x) := by
      rw [hq]
      exact scaleRoots_eval₂_eq_zero (RingHom.id _) hx
    have hm := hr _ hz i
    rwa [PowerSeries.coeff_C_mul] at hm

theorem splitAtInfinity_of_normalization [CharZero K] (h : VerticalAJ (AlgebraicClosure K))
    {M : ℕ} (hm : Q.Monic) (hd : 2 ≤ Q.natDegree)
    (hz : ∃ a u, IsUnit u ∧ localSeries (RingHom.id K) (Q.resultant Q.derivative) =
      MvPowerSeries.monomial (seriesIndex a 0) 1 * u)
    (he : ∀ (E : Type u) [Field E] (φ ψ : FractionRing K[X] →+* E),
      (∀ c : K, ψ (algebraMap K[X] _ (C c)) = φ (algebraMap K[X] _ (C c))) →
      reciprocal ψ = φ (algebraMap K[X] _ X) →
      graphPoly Q φ = (graphPoly P ψ).scaleRoots (PowerSeries.C (reciprocal ψ ^ M))) :
    SplitAtInfinity P :=
  (splitAtZero_of_vertical h hm hd hz).reciprocal he

end Schinzel.Toric
