module

public import Schinzel.ArchBidiscSum
public import Schinzel.ArchLocal

@[expose] public section

/-!
# Explicit scales for the local map of a Laurent polynomial

The logarithmic budget A pays separately for a bidisc bound, the
reciprocal transverse derivative, the reciprocal of a separated
subsum, and the interpolation constant. Radius exp(-9 A) suffices
in the transverse direction. Both logarithmic estimates use the
same implicit graph and are valid as soon as L ≥ 400 t A.
-/

namespace Schinzel.Arch
open Real Finset

variable {ι : Type*} {s u : Finset ι} {a b c : ι → ℂ} {C g D A : ℝ}

private theorem radius_budget (hA : 1 ≤ A) :
    8*exp A*exp (-(9*A)) ≤ exp (-A) ∧ exp (-(20*A)) < exp (-(9*A))^2 ∧
    2*exp A / exp (-A) ≤ exp (20*A) := by
  refine ⟨?_,?_,?_⟩
  · apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_exp,log_exp]
    linarith only [hA,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  · rw [sq, ← exp_add,exp_lt_exp]
    linarith
  · apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_exp,log_exp]
    linarith only [hA,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem jet_budget {j t : ℕ} {v : ℝ} (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hj : j < t) (hd : D^(t-1) * (t.factorial:ℝ) ≤ exp A)
    (hl : exp (-A) ≤ D^(t-1) * v) :
    exp A * (j.factorial:ℝ) * exp (-(20*A)) ≤ v := by
  have hd₀ : 0 < D := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos hd₀ (t-1))
  refine le_trans ?_ hl
  have hj' : (j.factorial:ℝ) ≤ t.factorial := by exact_mod_cast Nat.factorial_le hj.le
  calc
    _ = exp A * (D^(t-1)*j.factorial) * exp (-(20*A)) := by ring
    _ ≤ exp A * exp A * exp (-(20*A)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hj' (by positivity)).trans hd) (by positivity)) (by positivity)
    _ ≤ _ := by rw [← exp_add, ← exp_add, exp_le_exp]; linarith

theorem local_sum (hA : 1 ≤ A) (hC : 0 ≤ C) (hg : 0 < g) (hD : 1 ≤ D)
    (hsep : 2*(1+C) ≤ g*D) (ha : ∀ i ∈ s, ‖a i‖ ≤ C) (hb : ∀ i ∈ s, ‖b i‖ ≤ C)
    (hu : u ⊆ s) (hgap : ∀ i ∈ u, ∀ j ∈ s, j ∉ u → g ≤ ‖a i - a j‖)
    (hz : ∑ i ∈ s, c i = 0) (hn : ∑ i ∈ s, c i * a i ≠ 0)
    (hd : D^(s.card-1) * (s.card.factorial:ℝ) ≤ exp A)
    (hl : exp (-A) ≤ ‖∑ i ∈ u, c i‖)
    (hm : exp (-A) ≤ ‖∑ i ∈ s, c i * b i‖)
    (hM : (∑ i ∈ s, ‖c i‖) * (1+C)^2 * exp (2*C) ≤ exp A) :
    ∃ φ : ℂ → ℂ, ImplicitGraph (bidiscSum s a b c) (bidiscSum s a b (c*a))
        (bidiscSum s a b (c*b)) φ (exp A) (exp (-(9*A))) ∧
      ∀ L : ℝ, 400*s.card*A ≤ L →
        CriticalEstimate (bidiscSum s a b c) (bidiscSum s a b (c*a))
          (bidiscSum s a b (c*b)) φ s.card (20*A) L := by
  obtain ⟨j,hj,hj₀,hjet⟩ := separated_jet hC hg hD hsep ha hu hgap hz (exp_pos _) hl
  have h := bidiscSum_data hC ha hb (exp_pos _) hM
  obtain ⟨hr,hR,hs⟩ := radius_budget hA
  have hm' : exp (-A) ≤ ‖bidiscSum s a b (c*b) 0 0‖ := by
    simpa only [bidiscSum_zero, Pi.mul_apply] using hm
  have hr' : exp (-(9*A)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  obtain ⟨φ,hφ⟩ := h.implicit_graph (by rw [bidiscSum_zero,hz]) (hr.trans hm') (exp_pos _) hr'
  refine ⟨φ,hφ,fun L hL => hφ.critical_estimate h hr' ?_ (by linarith) hR ?_ ?_ ?_
    hj₀ hj (by linarith only [hL])⟩
  · simpa only [bidiscSum_zero, Pi.mul_apply] using hn
  · exact (exp_le_exp.mpr (by linarith)).trans hm'
  · exact (div_le_div_of_nonneg_left (by positivity) (exp_pos _) hm').trans hs
  · rw [bidiscSum_slice]
    exact jet_budget hA hD hj hd hjet

end Schinzel.Arch
