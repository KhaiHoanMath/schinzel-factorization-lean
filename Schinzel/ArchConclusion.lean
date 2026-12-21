module

public import Schinzel.ArchUniform

@[expose] public section

/-!
# Conclusion of the archimedean estimate
-/

namespace Schinzel.Arch
open Real Filter

variable {m : ℕ} {F : Laurent ℚ m} {K W D : ℝ}

private theorem eventually_large (F : Laurent ℚ m) (W : ℝ) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ (N:ℝ) ∧ 1 ≤ log N ∧ 1 ≤ log (log N) ∧
      W ≤ K*log (log N) ∧ 1 ≤ K*log N ∧ lineSize F * N ≤ exp (K*log N) := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop := tendsto_log_atTop.comp ht
  have hll : Tendsto (fun N : ℕ => log (log N)) atTop atTop := tendsto_log_atTop.comp hl
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (lineSize F)),hl.eventually (eventually_ge_atTop 1),
    hll.eventually (eventually_ge_atTop 1),hll.eventually (eventually_ge_atTop W)]
    with N hn hs hl hll hw
  have hl' := mul_le_mul_of_nonneg_right hK (zero_le_one.trans hl)
  refine ⟨hn,hl,hll,hw.trans (le_mul_of_one_le_left (zero_le_one.trans hll)
    (by linarith)),by linarith,?_⟩
  refine (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans ?_
  apply le_trans _ (exp_le_exp.mpr hl')
  rw [two_mul,exp_add,exp_log (zero_lt_one.trans_le hn)]

/-- This implication isolates the geometric and arithmetic estimates
for the transverse frames. Its conclusion is the exact hypothesis used
in the product formula for the rational ramification theorem. -/
theorem UniformFrames.archimedeanLoss (h : UniformFrames F) (hm : 2 ≤ m)
    (hf : F ≠ 0) (hfull : FullRank F) (hD : 0 ≤ D) : ArchimedeanLoss F D := by
  obtain ⟨C,K,hC,hK,h⟩ := h
  obtain ⟨W,hW,hcost,hprep⟩ := prepare_uniform hf hfull hC D
  have hc := (lineSize_nonneg F).trans hC
  have hsep : Outside (fun a => Generic (collisionSet F) a) :=
    ⟨collisionSet F,fun _ h => h⟩
  have hscale := outside_radius hm (eventually_large F W hK)
  refine ⟨finalConstant F.coeff.support.card C K D,finalConstant_pos _ hc (by linarith) hD,
    (h.and (hsep.and hscale)).mono ?_⟩
  rintro a ⟨ha,hgen,hN,hQ,hLL,hB,hH,hexp⟩ hcop L _ _ pb x hx _ hz hr
  obtain ⟨V,b,hb,⟨fr⟩,hV⟩ := ha hcop
  obtain ⟨u,hu⟩ := hprep a _ _ hgen hN hB hH hexp
  exact regular_bound hf hfull hK hQ hLL (hcost.trans hB) hu hb fr hV pb hx hz hr

end Schinzel.Arch
