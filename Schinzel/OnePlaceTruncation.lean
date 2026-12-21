module

public import Schinzel.OnePlaceDescent

@[expose] public section

/-!
# Evaluation at the roots of a divisor over the base field

Any nonsingular family of truncations of the ambient polynomial gives
the same lower bound at a prescribed infinite place. In particular,
the bound applies to the completed systems used for the covers.
-/

noncomputable section
namespace Schinzel
open Polynomial Matrix NumberField Real

variable {K L : Type*} [Field K] [Field L] {d N : ℕ} {P H : K[X]}

theorem upperCut_map (φ : K →+* L) (P : K[X]) (k : ℕ) :
    (upperCut P k).map φ = upperCut (P.map φ) k := by
  ext i
  rw [coeff_map, upperCut_coeff, upperCut_coeff, coeff_map]

theorem lowerCut_map (φ : K →+* L) (P : K[X]) (k : ℕ) :
    (lowerCut P k).map φ = lowerCut (P.map φ) k := by
  ext i
  rw [coeff_map, lowerCut_coeff, lowerCut_coeff, coeff_map]
  split <;> simp

theorem upperCut_place_bound (ψ : K →+* L) {x : L} (hx : x ≠ 0)
    (hr : (P.map ψ).eval x = 0) (k : ℕ) (w : InfinitePlace K) (φ : L →+* ℂ)
    (hext : ∀ c, ‖φ (ψ c)‖ = w c) :
    ‖φ ((upperCut P k).eval₂ ψ x)‖ ≤ archSum P w := by
  have h := truncation_eval_bound (InfinitePlace.mk φ).val hx hr k
  have hrest (c : K) : (InfinitePlace.mk φ).val (ψ c) = w c := hext c
  rw [support_map_of_injective _ ψ.injective] at h
  simp_rw [coeff_map, hrest] at h
  rw [eval₂_eq_eval_map, upperCut_map]
  exact h

theorem upperCut_root_of_dvd (ψ : K →+* L) (hdv : H ∣ P) {a : K} (z : Fin d → L)
    (he : H.map ψ = C (ψ a) * ∏ i, (X - C (z i))) (j : Fin d) :
    (P.map ψ).eval (z j) = 0 := by
  obtain ⟨Q, hQ⟩ := hdv
  rw [hQ, Polynomial.map_mul, he, eval_mul, eval_mul, eval_prod,
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [eval_sub, eval_X, eval_C, sub_self]),
    mul_zero, zero_mul]

variable [NumberField K] [Algebra K L] [Algebra.IsAlgebraic K L] [NeZero d]

/-- The determinant estimate at the same infinite place for every
nonsingular choice of truncations. There is no degree cost for L. -/
theorem one_place_upperCut (hp : P ≠ 0) (hdv : H ∣ P) {a : K} (ha : a ≠ 0)
    (z : Fin d → L) (hz : ∀ i, z i ≠ 0)
    (he : H.map (algebraMap K L) = C (algebraMap K L a) * ∏ i, (X - C (z i)))
    (k : Fin d → ℕ)
    (hd : (Matrix.of fun i j => (upperCut P (k i)).eval₂ (algebraMap K L) (z j)).det ≠ 0)
    (hN : d ≤ N) (w : InfinitePlace K) (φ : L →+* ℂ)
    (hext : ∀ x, ‖φ (algebraMap K L x)‖ = w x) :
    d * log N - (Module.finrank ℚ K : ℝ) *
      (d * log N - discriminantHeight H + 2*d*coefficientHeight P) ≤
        2 * log (‖φ (Matrix.of fun i j =>
          (upperCut P (k i)).eval₂ (algebraMap K L) (z j)).det‖ / archSum P w ^ d) := by
  have hr := upperCut_root_of_dvd (algebraMap K L) hdv z he
  refine one_place_descent hp ha z he _ hd ?_ ?_ ?_ hN w φ hext
  · exact fun v i => ⟨upperCut P (k i), fun m => by rw [upperCut_coeff]; exact le_gauss v P _,
      fun _ => rfl⟩
  · intro v i
    refine ⟨lowerCut P (k i), fun m => ?_, fun j => ?_⟩
    · rw [lowerCut_coeff]
      split
      · rw [FinitePlace.coe_apply, v.val.map_neg]
        exact le_gauss v P _
      · rw [map_zero]
        exact gauss_nonneg v P
    · rw [Matrix.of_apply, eval₂_eq_eval_map, eval₂_eq_eval_map, lowerCut_map, upperCut_map]
      exact truncation_at_root (hz j) (hr j) (k i)
  · exact fun u ψ hu i j => upperCut_place_bound _ (hz j) (hr j) (k i) u ψ hu

end Schinzel
