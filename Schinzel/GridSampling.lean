module

public import Schinzel.GridSamplingWindow
public import Schinzel.GridSamplingPhase

@[expose] public section

/-!
# Sampling on a single sheet

We use a Fejér majorant for the frequency window. The estimate and its
dual hold for arbitrary complex coefficients and include zero frequency.
There is no integrality assumption on the scale M.
-/

noncomputable section
namespace Schinzel.Grid
open Finset
open scoped ComplexConjugate

variable {ι : Type*} {s : Finset ι} {x : ι → ℝ} {M : ℝ} {J R : ℕ}

theorem dual_sampling (ho : ArcOccupancy s x M R)
    (hs : ∀ i ∈ s, ∀ k ∈ s, |x i - x k| ≤ 1)
    (hM : 1 ≤ M) (hJ : (J : ℝ) ≤ 3 * M) (c : ι → ℂ) :
    (∑ j ∈ Icc (-(J : ℤ)) J, ‖sheetSum s (unitTurn ∘ x) c j‖^2) ≤
      360 * (R : ℝ) * M * ∑ i ∈ s, ‖c i‖^2 := by
  let T := ⌈9 * M⌉₊
  have h₁ : 9 * M ≤ T := Nat.le_ceil _
  have h₂ : (T : ℝ) ≤ 10 * M := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 9 * M from by linarith)
    unfold T
    linarith
  have h₃ : 3 * J ≤ T := by
    exact_mod_cast (show 3 * (J : ℝ) ≤ T from by linarith)
  have hp : 0 < M := by linarith
  have ht : M ≤ T := by linarith
  have hz : ∀ i ∈ s, ‖(unitTurn ∘ x) i‖ = 1 := fun _ _ => norm_unitTurn _
  have hA : ∀ i ∈ s, (∑ k ∈ s, fejer T ((unitTurn ∘ x) i) ((unitTurn ∘ x) k)) ≤
      (T : ℝ)^2 * (12 * R) :=
    fun i hi => fejer_row ho hp ht (x i) (fun k hk => hs k hk i hi)
  apply le_of_mul_le_mul_left _ (hp.trans_le ht)
  refine (sheetSum_window hz c hA h₃).trans ?_
  have hpos := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (Nat.cast_nonneg R))
    (sum_nonneg (s := s) fun i _ => sq_nonneg ‖c i‖)
  linarith only [mul_le_mul_of_nonneg_right h₂ hpos]

theorem norm_sum_mul_sq {κ : Type*} (U : Finset κ) (a b : κ → ℂ) :
    ‖∑ j ∈ U, a j * b j‖^2 ≤ (∑ j ∈ U, ‖a j‖^2) * ∑ j ∈ U, ‖b j‖^2 := by
  have h := norm_sum_le U fun j => a j * b j
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sum_mul_sq_le_sq_mul_sq ..)

/-- The sampling inequality in coefficient form. Negative powers and
arbitrary subsets of the frequency interval are permitted. -/
theorem sampling (ho : ArcOccupancy s x M R)
    (hs : ∀ i ∈ s, ∀ k ∈ s, |x i - x k| ≤ 1)
    (hM : 1 ≤ M) (hJ : (J : ℝ) ≤ 3 * M)
    {U : Finset ℤ} (hu : U ⊆ Icc (-(J : ℤ)) J) (a : ℤ → ℂ) :
    (∑ i ∈ s, ‖∑ j ∈ U, a j * unitTurn (x i) ^ j‖^2) ≤
      360 * (R : ℝ) * M * ∑ j ∈ U, ‖a j‖^2 := by
  let p (i : ι) := ∑ j ∈ U, a j * unitTurn (x i) ^ j
  let c (i : ι) := conj (p i)
  let A := ∑ i ∈ s, ‖p i‖^2
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have he : (∑ j ∈ U, a j * sheetSum s (unitTurn ∘ x) c j) = (A : ℂ) := by
    simp only [sheetSum, mul_sum, Function.comp_apply, A, Complex.ofReal_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    change _ = p i * c i
    unfold p
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hdu := dual_sampling ho hs hM hJ c
  simp only [c, Complex.norm_conj] at hdu
  have hd : (∑ j ∈ U, ‖sheetSum s (unitTurn ∘ x) c j‖^2) ≤ 360 * (R : ℝ) * M * A :=
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans hdu
  have hb := (norm_sum_mul_sq U a (sheetSum s (unitTurn ∘ x) c)).trans
    (mul_le_mul_of_nonneg_left hd (sum_nonneg fun _ _ => sq_nonneg _))
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA] at hb
  change A ≤ _
  rcases hA.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  · apply le_of_mul_le_mul_right _ h
    linarith only [hb]

end Schinzel.Grid
