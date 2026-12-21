module

public import Schinzel.LogExtrapolation
public import Schinzel.MeasureHeight

@[expose] public section

/-!
# Dobrowolski's lower bound for the Mahler measure

We use an integer parameter m. For degree at most m^m the logarithmic
Mahler measure is bounded below by an absolute constant times m⁻³.
Taking the least such m gives the usual order (log log d / log d)³.
The bound is uniform in the ambient number field.
-/

namespace Schinzel
open Polynomial Module IntermediateField
universe u

private theorem simple_embeddings {E : Type*} [Field E] [NumberField E] (z : E) :
    ((minpoly ℚ z).map (algebraMap ℚ ℂ)).mahlerMeasure =
      ∏ φ : ℚ⟮z⟯ →+* ℂ, max 1 ‖φ (AdjoinSimple.gen ℚ z)‖ := by
  classical
  let b := adjoin.powerBasis (IsIntegral.of_finite ℚ z)
  let : Fintype (ℚ⟮z⟯ →ₐ[ℚ] ℂ) := PowerBasis.AlgHom.fintype b
  have he : minpoly ℚ b.gen = minpoly ℚ z := by
    rw [← minpoly.algebraMap_eq (algebraMap ℚ⟮z⟯ E).injective]
    rfl
  rw [← he, mahler_minpoly_embeddings b]
  exact (Fintype.prod_equiv (RingHom.equivRatAlgHom ℚ⟮z⟯ ℂ) _ _ (fun _ => rfl)).symm

/-- An explicit version with an integral parameter. -/
theorem dobrowolski {m : ℕ} (hm : 2^20 ≤ m) {E : Type u} [Field E] [NumberField E]
    (z : E) : IsIntegral ℤ z → Function.Injective (fun i : ℕ => z ^ i) →
      (minpoly ℚ z).natDegree ≤ m ^ m →
      2 < ((minpoly ℚ z).map (algebraMap ℚ ℂ)).mahlerMeasure ^ (2^30 * m^3) := by
  generalize he : (minpoly ℚ z).natDegree = d
  induction d using Nat.strongRecOn generalizing z with
  | ind d ih =>
    intro hi hz hd
    by_cases hdrop : ∃ p : ℕ, p.Prime ∧ (minpoly ℚ (z ^ p)).natDegree < d
    · obtain ⟨p, hpr, hlt⟩ := hdrop
      obtain ⟨y, hy, hy', hdy, hm⟩ := weak_measure_descent hi hz hpr (hlt.trans_eq he.symm)
      have hpos : 1 ≤ ((minpoly ℚ y).map (algebraMap ℚ ℂ)).mahlerMeasure :=
        one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
          rw [((minpoly.monic (IsIntegral.of_finite ℚ y)).map _).leadingCoeff, norm_one])
      rw [he] at hdy
      exact (ih _ hdy y rfl hy hy' (hdy.le.trans hd)).trans_le
        (pow_le_pow_left₀ (zero_le_one.trans hpos) hm _)
    let w := AdjoinSimple.gen ℚ z
    have hw : IsIntegral ℤ w := (isIntegral_algebraMap_iff (B := E)).mp hi
    have hw' : Function.Injective (fun i : ℕ => w ^ i) := by
      intro i j hij
      apply hz
      have hh := congrArg (algebraMap ℚ⟮z⟯ E) hij
      rw [map_pow, map_pow, show algebraMap ℚ⟮z⟯ E w = z from rfl] at hh
      exact hh
    have hdim : finrank ℚ ℚ⟮z⟯ = d := (adjoin.finrank (IsIntegral.of_finite ℚ z)).trans he
    have hdeg (p : ℕ) (hpr : p.Prime) : (minpoly ℚ (w ^ p)).natDegree = finrank ℚ ℚ⟮z⟯ := by
      refine le_antisymm (minpoly.natDegree_le _) ?_
      rw [hdim, ← minpoly.algebraMap_eq (algebraMap ℚ⟮z⟯ E).injective, map_pow]
      exact le_of_not_gt fun h => hdrop ⟨p, hpr, h⟩
    rw [simple_embeddings]
    exact Dobrowolski.extrapolate hw hw' hdeg hm (hdim.trans_le hd)

/-- The unnormalized height includes the denominator, so the
integrality assumption can be dropped. -/
theorem dobrowolski_height {m : ℕ} (hm : 2^20 ≤ m) {E : Type u} [Field E] [NumberField E]
    (z : E) (hz : Function.Injective (fun i : ℕ => z ^ i))
    (hd : finrank ℚ E ≤ m ^ m) :
    2 ≤ Height.mulHeight₁ z ^ (2^30 * m^3) := by
  by_cases hi : IsIntegral ℤ z
  · have hpos : 1 ≤ ((minpoly ℚ z).map (algebraMap ℚ ℂ)).mahlerMeasure :=
      one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
        rw [((minpoly.monic (IsIntegral.of_finite ℚ z)).map _).leadingCoeff, norm_one])
    exact (dobrowolski hm z hi hz ((minpoly.natDegree_le _).trans hd)).le.trans
      (pow_le_pow_left₀ (zero_le_one.trans hpos) (mahler_le_mulHeight z) _)
  · have h2 := two_le_mulHeight_of_not_integral hi
    have hm' : 0 < m := by omega
    exact h2.trans (le_self_pow₀ (le_trans (by norm_num) h2) (by positivity))

end Schinzel
