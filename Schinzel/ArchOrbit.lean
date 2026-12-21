module

public import Schinzel.ArchJet
public import Schinzel.ArchEmbedding
public import Schinzel.OnePlaceConjugates

@[expose] public section

/-!
# Summing critical costs over one orbit

The logarithmic coordinate used for the analytic estimate has the
same leading coefficient as the integer binomial jet. Consequently
its contribution is covered by the ordinary absolute height. The
only term involving the possibly large coordinate S is the contact
of S with one.
-/

namespace Schinzel.Arch
open Real Finset NumberField Module FiniteJet

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {K : Type*} [Field K] [NumberField K] {v : ι → K}
variable {S A W : K} {R : (K →+* ℂ) → Mark ι} {H : ℝ}

theorem orbit_mass (hv : ∀ σ i, i ∈ s → (R σ).coeff n c i = σ (v i)) :
    ∑ σ, log (1 + (R σ).mass s n c) ≤
      (finrank ℚ K:ℝ) * (log (1+s.card) + 2*∑ i ∈ s, pointHeight (v i)) := by
  have hσ (σ : K →+* ℂ) : log (1 + (R σ).mass s n c) ≤
      log (1+s.card) + ∑ i ∈ s, |log ‖σ (v i)‖| := by
    let B := ∑ i ∈ s, |log ‖σ (v i)‖|
    have hb : 0 ≤ B := by unfold B; positivity
    have hm : (R σ).mass s n c ≤ s.card * exp B := by
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun i hi => ?_
      rw [hv σ i hi]
      by_cases hn : σ (v i) = 0
      · rw [hn,norm_zero]; exact (exp_pos _).le
      exact (log_le_iff_le_exp (norm_pos_iff.mpr hn)).mp
        ((le_abs_self _).trans (single_le_sum (f := fun i => |log ‖σ (v i)‖|)
          (fun _ _ => abs_nonneg _) hi))
    have hp := (R σ).mass_nonneg s n c
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add,exp_log (by positivity),add_mul,one_mul]
    exact add_le_add (one_le_exp_iff.mpr hb) hm
  refine (sum_le_sum (fun σ _ => hσ σ)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Embeddings.card,sum_comm,mul_add]
  refine add_le_add le_rfl ?_
  apply le_trans (sum_le_sum fun i _ => embeddings_abs_log_le (v i))
  rw [← mul_sum]
  exact le_of_eq (by ring)

noncomputable def contact (z : K) : ℝ :=
  (∑ w : InfinitePlace K, w.mult * max (-log (w (z-1))) 0) / (finrank ℚ K:ℝ)

theorem sum_contact (z : K) :
    (∑ σ : K →+* ℂ, max 0 (-log ‖σ z-1‖)) = (finrank ℚ K:ℝ)*contact z := by
  rw [contact,mul_div_cancel₀ _ (by exact_mod_cast finrank_pos.ne'),
    infinitePlace_sum (fun w : InfinitePlace K => max (-log (w (z-1))) 0)]
  refine sum_congr rfl fun σ _ => ?_
  change max 0 _ = max (-log ‖σ (z-1)‖) 0
  rw [map_sub,map_one,max_comm]

theorem orbit_loss (hS : ∀ σ, (R σ).S = σ S)
    (ha : ∀ σ, (R σ).transverse s n c = σ A)
    (hw : S = 1 → ∀ σ, taylor ((R σ).series s n c) ((R σ).order s n c) = σ W) :
    ∑ σ, (R σ).valueLoss s n c ≤ (finrank ℚ K:ℝ) *
      (log 2 + 2*pointHeight A + 2*pointHeight W + contact S) := by
  have hσ (σ : K →+* ℂ) : (R σ).valueLoss s n c ≤
      log 2 + |log ‖σ A‖| + |log ‖σ W‖| + max 0 (-log ‖σ S-1‖) := by
    have hh (x : ℝ) : max 0 (-x) ≤ |x| := max_le (abs_nonneg _) (neg_le_abs _)
    have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
    rw [Mark.valueLoss,hS,ha]
    split
    next h =>
      have hs : S = 1 := σ.injective (h.trans (map_one σ).symm)
      rw [hw hs]
      exact (hh _).trans ((le_add_of_nonneg_left (add_nonneg hl (abs_nonneg _))).trans
        (le_add_of_nonneg_right (le_max_left _ _)))
    next =>
      exact add_le_add (le_trans (add_le_add le_rfl (hh _))
        (le_add_of_nonneg_right (abs_nonneg _))) le_rfl
  refine (sum_le_sum fun σ _ => hσ σ).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_contact,
    sum_const,nsmul_eq_mul,card_univ,Embeddings.card]
  linarith only [embeddings_abs_log_le A,embeddings_abs_log_le W]

end Schinzel.Arch
