module

public import Schinzel.SparseNorm

@[expose] public section

/-!
# Interpolation and extrapolation budgets

For d complex embeddings, allocate T boxes at each embedding. The
absolute value of a jet is bounded by a polynomial in D times the
D-th power of the local contribution to the Mahler measure.
-/

noncomputable section
namespace Schinzel.Dobrowolski
open Polynomial NumberField

variable {ι : Type*} [Fintype ι] {d T x D : ℕ}

/-- A bound for the total number of boxes. The dependence on the
conjugates enters only through their product. -/
theorem jet_budget (hι : Fintype.card ι = d) (hd : 0 < d) (hD : D = d * x)
    {R : ℕ} (A : ℝ) (hA : 0 ≤ A) (a : ι → ℝ) (ha : ∀ i, 1 ≤ a i) (hm : (∏ i, a i) ^ x ≤ R)
    (hc : (16 * A * (R : ℝ)) ^ (2 * T) < (R : ℝ) ^ x) :
    (∏ ij : Fin T × ι, (16 * (A * a ij.2 ^ D)) ^ 2) < (R : ℝ) ^ D := by
  have hnon : 0 ≤ ∏ i, a i := Finset.prod_nonneg fun i _ => zero_le_one.trans (ha i)
  have hprod : (∏ i, a i) ^ D ≤ (R : ℝ) ^ d := by
    rw [hD, mul_comm d, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hm d
  have hB : (16 : ℝ)^d * ((A)^d * (∏ i, a i)^D) ≤ (16 * A * (R : ℝ))^d := by
    calc
      _ ≤ (16 : ℝ)^d * ((A)^d * (R : ℝ)^d) := by gcongr
      _ = _ := by rw [← mul_pow, ← mul_pow]; ring
  rw [Fintype.prod_prod_type]
  change (∏ _ : Fin T, ∏ i : ι, (16 * (A * a i ^ D)) ^ 2) < _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_pow, Finset.card_univ, hι]
  refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀
    (by positivity) hB 2) T) ?_
  rw [← pow_mul, ← pow_mul, mul_comm d (2 * T), pow_mul _ (2*T) d]
  exact (pow_lt_pow_left₀ hc (by positivity) hd.ne').trans_eq (by rw [← pow_mul, hD, mul_comm])

variable {E : Type*} [Field E] [NumberField E]

/-- Once divisibility by p^T is known, a single nonzero value forces
p^T ≤ 2R²D. This estimate uses all embeddings with their multiplicities. -/
theorem extrapolation_bound {z : E} {p R : ℕ} {Q : ℤ[X]}
    (hp : 0 < p) (hne : aeval (z ^ p) Q ≠ 0)
    (hi : IsIntegral ℤ (aeval (z ^ p) Q / (p : E) ^ T))
    (hd : D = Module.finrank ℚ E * x)
    (hq : Q.natDegree ≤ D)
    (hb : (Q.map (algebraMap ℤ ℂ)).sum (fun _ c => ‖c‖) ≤ 2 * (R : ℝ) * (D : ℝ))
    (hm : (∏ φ : E →+* ℂ, max 1 ‖φ z‖) ^ (p * x) ≤ R) :
    p ^ T ≤ 2 * R * D * R := by
  have hp' : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hl := one_le_prod_embeddings (div_ne_zero hne (pow_ne_zero T hp')) hi
  simp only [map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Embeddings.card] at hl
  rw [one_le_div (by positivity)] at hl
  have hm1 (φ : E →+* ℂ) : 1 ≤ max 1 ‖φ z‖ := le_max_left _ _
  let d := Module.finrank ℚ E
  have h : ((p : ℝ)^T)^d ≤ (2 * (R : ℝ) * (D : ℝ) * R)^d := by
    refine hl.trans ?_
    calc
      _ ≤ ∏ φ : E →+* ℂ, (2 * (R : ℝ) * (D : ℝ)) * (max 1 ‖φ z‖) ^ (p * D) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun φ _ => ?_
        refine (norm_embedding_aeval_le φ (z ^ p) Q).trans ?_
        apply mul_le_mul hb _ (by positivity) (by positivity)
        rw [map_pow, norm_pow, pow_mul]
        have hm2 : max 1 (‖φ z‖ ^ p) ≤ (max 1 ‖φ z‖)^p :=
          max_le (one_le_pow₀ (hm1 φ)) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
        exact (pow_le_pow_left₀ (by positivity) hm2 _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (hm1 φ)) hq)
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
          Finset.card_univ, Embeddings.card,
          show p * D = p * x * d by rw [hd]; unfold d; ring, pow_mul]
        calc
          _ ≤ (2 * (R : ℝ) * (D : ℝ))^d * (R : ℝ)^d := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (pow_nonneg (Finset.prod_nonneg fun φ _ =>
              zero_le_one.trans (hm1 φ)) _) hm _
          _ = _ := by rw [← mul_pow]
  have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (Module.finrank_pos (R := ℚ) (M := E)).ne').mp h
  exact_mod_cast hle

end Schinzel.Dobrowolski
