module

public import Schinzel.NormRank
public import Schinzel.FactorExistence

@[expose] public section

/-!
# A rational equation containing a prescribed component

The norm of an irreducible Laurent polynomial can be a proper power.
Primality over the given field selects a rational irreducible factor
whose scalar extension contains the original component. This suffices
to descend full rank, since extension of coefficients preserves
support and multiplication cannot decrease affine rank.
-/

namespace Schinzel
open AddMonoidAlgebra

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

attribute [local instance] laurent_ufd

theorem rational_equation (hi : Irreducible J) (hr : FullRank J) :
    ∃ R : Laurent ℚ n, Irreducible R ∧ FullRank R ∧
      J ∣ mapRingHom (Vec n) (algebraMap ℚ K) R := by
  let φ := mapRingHom (Vec n) (algebraMap ℚ K)
  have choose (P : Laurent ℚ n) (hp : P ≠ 0) (hd : J ∣ φ P) :
      ∃ R : Laurent ℚ n, Irreducible R ∧ J ∣ φ R := by
    induction P using WfDvdMonoid.induction_on_irreducible with
    | zero => exact (hp rfl).elim
    | unit u hu => exact (hi.not_isUnit (isUnit_of_dvd_unit hd (hu.map φ))).elim
    | mul A R hA hR ih =>
      rw [map_mul] at hd
      exact (hi.prime.dvd_or_dvd hd).elim (fun h => ⟨R, hR, h⟩) (ih hA)
  obtain ⟨R, hR, hd⟩ := choose (rationalNorm J) (rationalNorm_ne_zero hi.ne_zero)
    (dvd_rationalNorm J)
  refine ⟨R, hR, ?_, hd⟩
  have hn : φ R ≠ 0 :=
    (map_ne_zero_iff _ (laurent_map_injective (G := Vec n) (algebraMap ℚ K))).mpr hR.ne_zero
  have hs : (φ R).coeff.support = R.coeff.support := by
    ext v
    simp [φ, Finsupp.mem_support_iff, coeff_mapRingHom]
  simpa only [FullRank, hs] using hr.of_dvd hd hn

end Schinzel
