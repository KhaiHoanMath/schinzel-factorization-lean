module

public import Schinzel.ArchHeights

@[expose] public section

/-!
# A common budget for all the required local inequalities

One nonempty proper block and one nonvanishing integer combination
of the terms suffice. Both are chosen over the rational field and
used at every embedding.
-/

namespace Schinzel.Arch
open Real NumberField Module Finset

variable {L : Type*} [Field L] {ι : Type*}
variable {s u : Finset ι} {e : ι → ℤ} {v : ι → L} {B : ℝ}

noncomputable def budget (s u : Finset ι) (v : ι → L) (e : ι → ℤ)
    (B : ℝ) (σ : L →+* ℂ) : ℝ :=
  B + (∑ i ∈ s, |log ‖σ (v i)‖|) + |log ‖σ (∑ i ∈ u, v i)‖| +
    |log ‖σ (∑ i ∈ s, v i * (e i:L))‖|

theorem budget_ge (s u : Finset ι) (v : ι → L) (e : ι → ℤ)
    (B : ℝ) (σ : L →+* ℂ) : B ≤ budget s u v e B σ := by
  unfold budget
  have hp : 0 ≤ ∑ i ∈ s, |log ‖σ (v i)‖| := by positivity
  linarith only [hp,abs_nonneg (log ‖σ (∑ i ∈ u, v i)‖),
    abs_nonneg (log ‖σ (∑ i ∈ s, v i * (e i:L))‖)]

theorem budget_term (σ : L →+* ℂ) (u : Finset ι) (v : ι → L)
    (e : ι → ℤ) (B : ℝ) (i : ι) (hi : i ∈ s) :
    ‖σ (v i)‖ ≤ exp (budget s u v e B σ - B) := by
  by_cases hn : σ (v i) = 0
  · rw [hn,norm_zero]; exact (exp_pos _).le
  apply (log_le_iff_le_exp (norm_pos_iff.mpr hn)).mp
  have h := single_le_sum (s := s) (f := fun k => |log ‖σ (v k)‖|)
    (fun k _ => abs_nonneg _) hi
  unfold budget
  linarith only [h,le_abs_self (log ‖σ (v i)‖),abs_nonneg (log ‖σ (∑ i ∈ u, v i)‖),
    abs_nonneg (log ‖σ (∑ i ∈ s, v i * (e i:L))‖)]

theorem budget_block (σ : L →+* ℂ) (s : Finset ι) (e : ι → ℤ)
    (hB : 0 ≤ B) (h : ∑ i ∈ u, v i ≠ 0) :
    exp (-budget s u v e B σ) ≤ ‖σ (∑ i ∈ u, v i)‖ := by
  apply (le_log_iff_exp_le (norm_pos_iff.mpr ((map_ne_zero σ).mpr h))).mp
  unfold budget
  have hp : 0 ≤ ∑ i ∈ s, |log ‖σ (v i)‖| := by positivity
  linarith only [hB,hp,neg_le_abs (log ‖σ (∑ i ∈ u, v i)‖),
    abs_nonneg (log ‖σ (∑ i ∈ s, v i * (e i:L))‖)]

theorem budget_weighted (σ : L →+* ℂ) (u : Finset ι) (B : ℝ)
    (h : ∑ i ∈ s, v i * (e i:L) ≠ 0) :
    exp B * exp (-budget s u v e B σ) ≤ ‖σ (∑ i ∈ s, v i * (e i:L))‖ := by
  rw [← exp_add]
  apply (le_log_iff_exp_le (norm_pos_iff.mpr ((map_ne_zero σ).mpr h))).mp
  unfold budget
  have hp : 0 ≤ ∑ i ∈ s, |log ‖σ (v i)‖| := by positivity
  linarith only [hp,abs_nonneg (log ‖σ (∑ i ∈ u, v i)‖),
    neg_le_abs (log ‖σ (∑ i ∈ s, v i * (e i:L))‖)]
variable [NumberField L]

theorem sum_budget (hu : u ⊆ s) (hu' : u.Nonempty)
    (he : ∀ i ∈ s, log⁺ ‖e i‖ ≤ B)
    (hs : log s.card ≤ B) (hv : (∑ i ∈ s, pointHeight (v i)) ≤ B) :
    ∑ σ : L →+* ℂ, budget s u v e B σ ≤
      (11+2*s.card)*B*(finrank ℚ L:ℝ) := by
  have h₁ : (∑ σ : L →+* ℂ, ∑ i ∈ s, |log ‖σ (v i)‖|) ≤ 2*(finrank ℚ L:ℝ)*B := by
    rw [sum_comm]
    refine (sum_le_sum fun i _ => embeddings_abs_log_le (v i)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hu₀ : pointHeight (∑ i ∈ u, v i) ≤ 2*B := by
    refine (height_sum _ _).trans ?_
    rw [two_mul]
    exact add_le_add ((log_le_log (Nat.cast_pos.mpr (card_pos.mpr hu'))
      (Nat.cast_le.mpr (card_le_card hu))).trans hs)
      ((sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => pointHeight_nonneg (v i))).trans hv)
  have he₀ : pointHeight (∑ i ∈ s, v i * (e i:L)) ≤ B+B+s.card*B :=
    (height_sum_weighted v he).trans (add_le_add (add_le_add hs hv) le_rfl)
  have h₂ := (embeddings_abs_log_le _).trans
    (mul_le_mul_of_nonneg_left hu₀ (by positivity))
  have h₃ := (embeddings_abs_log_le _).trans
    (mul_le_mul_of_nonneg_left he₀ (by positivity))
  simp only [budget,sum_add_distrib,sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
  linarith only [h₁,h₂,h₃]

end Schinzel.Arch
