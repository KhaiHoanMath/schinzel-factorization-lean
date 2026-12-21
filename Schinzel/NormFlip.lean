module

public import Schinzel.AbsoluteOrbit
public import Schinzel.OneVariable
public import Schinzel.NormCorrelation

@[expose] public section

/-!
# Partial reciprocals of absolute norms

For a factorization of a specialization over K, take the partial reciprocal
of the induced rational factorization of its norm. The number of terms is
uniformly bounded. The autocorrelation argument applies over K to the
original factor of the norm even when the norm itself is reducible.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra
variable {n : ℕ} {K : Type*} [Field K] [NumberField K]

private theorem map_spec_general {E L : Type*} [Field E] [Field L] (a : Vec n)
    (φ : E →+* L) (P : Laurent E n) :
    mapRingHom ℤ φ (spec a P) = spec a (mapRingHom (Vec n) φ P) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom φ (line a)) P

theorem spec_rationalNorm (a : Vec n) (F : Laurent K n) :
    spec a (rationalNorm F) = rationalNorm (spec a F) := by
  apply laurent_map_injective (algebraMap ℚ (AlgebraicClosure K))
  rw [map_spec_general, rationalNorm_spec, rationalNorm_spec, map_prod]
  simp only [map_spec_general]

namespace NormFlip
variable {G : Type*} [AddCommGroup G]

/-- The absolute norm viewed in the original field. -/
def orbit (F : AddMonoidAlgebra K G) : AddMonoidAlgebra K G :=
  mapRingHom G (algebraMap ℚ K) (rationalNorm F)

theorem orbit_mul (P Q : AddMonoidAlgebra K G) : orbit (P * Q) = orbit P * orbit Q := by
  rw [orbit, orbit, orbit, rationalNorm_mul, map_mul]

theorem spec_orbit (a : Vec n) (F : Laurent K n) :
    spec a (orbit F) = orbit (spec a F) := by
  rw [orbit, orbit, ← spec_rationalNorm]
  exact (DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom (algebraMap ℚ K) (line a))
    (rationalNorm F)).symm

theorem mirror_orbit (F : Laurent K n) : mirror (orbit F) = orbit (mirror F) := by
  rw [orbit, orbit, ← mirror_rationalNorm]
  exact (laurent_map_pull _ _ _).symm

theorem dvd_orbit (P : LaurentPolynomial K) : P ∣ orbit P := by
  have he : RankOne.power 1 P = P := by
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => exact map_zero _
    | add _ _ ha hb => rw [map_add, ha, hb]
    | single i c =>
      rw [LaurentPolynomial.single_eq_C_mul_T, map_mul, RankOne.power_C, RankOne.power_T, one_mul]
  have h := map_dvd (spec (RankOne.coordinate.symm 1)) (dvd_rationalNorm (RankOne.collapse.symm P))
  change spec _ _ ∣ spec _ (orbit _) at h
  rwa [spec_orbit, RankOne.spec_expand, he] at h

theorem outside_bound (F : Laurent K n) :
    ∃ M : ℕ, Outside (fun a => ∀ A B : LaurentPolynomial K, spec a F = A * B →
      (orbit A * RankOne.power (-1) (orbit B)).coeff.support.card ≤ M) := by
  obtain ⟨M, hM⟩ := outside_flip_bound (rationalNorm F)
  refine ⟨M, hM.mono ?_⟩
  intro a ha A B he
  have hs := ha (rationalNorm A) (rationalNorm B) (by rw [spec_rationalNorm, he, rationalNorm_mul])
  rw [orbit, orbit, power_neg_one_eq_invert, ← Flip.map_invert, ← map_mul]
  rw [power_neg_one_eq_invert] at hs
  have hsupport (P : LaurentPolynomial ℚ) :
      (mapRingHom ℤ (algebraMap ℚ K) P).coeff.support = P.coeff.support := by
    ext i
    simp only [Finsupp.mem_support_iff, coeff_mapRingHom, map_ne_zero]
  rw [hsupport]
  exact hs

theorem outside_divisor (hn : 0 < n) (F : Laurent K n) :
    Outside (fun a => StableAlong F a → ∀ A B : LaurentPolynomial K, spec a F = A * B →
      spec a F ∣ orbit A * RankOne.power (-1) (orbit B) ∨
      spec a F ∣ orbit B * RankOne.power (-1) (orbit A)) := by
  obtain ⟨M, hM⟩ := outside_bound F
  refine (hM.and (outside_partial_divisor hn F (orbit F) (dvd_rationalNorm F) M)).mono ?_
  rintro a ⟨hb, hc⟩ hs A B he
  have h := hc hs _ (hb A B he) (by rw [spec_orbit, he, orbit_mul, flip_identity])
  refine h.imp_right ?_
  intro hd
  rw [map_mul, power_neg_one_eq_invert (RankOne.power (-1) _),
    power_neg_one_eq_invert (orbit B), LaurentPolynomial.involutive_invert _, mul_comm] at hd
  exact hd

end NormFlip
end Schinzel
