module

public import Schinzel.RamHeightIndex

@[expose] public section

/-!
# The field discriminant in terms of the projective height of a basis

Expand the determinant of the embedding matrix. Bounding each term
separately costs log d more than Hadamard's inequality, harmless here.
-/

noncomputable section
namespace Schinzel.Critical
open NumberField Module Real Height
open scoped Classical

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

private theorem matrix_bound [DecidableEq ι] (M : Matrix ι ι ℂ) (u : ι → ℝ)
    (hu : ∀ i j, ‖M i j‖ ≤ u j) :
    ‖M.det‖ ≤ (Fintype.card ι : ℝ)^(Fintype.card ι) * ∏ i, u i := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hs (σ : Equiv.Perm ι) (_ : σ ∈ Finset.univ) :
      ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ ∏ i, u i := by
    have he (z : ℂ) : ‖Equiv.Perm.sign σ • z‖ = ‖z‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [he,norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hu _ _)
  refine (Finset.sum_le_sum hs).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow _)
    (Finset.prod_nonneg fun i _ => (norm_nonneg (M i i)).trans (hu i i))

private def arch (b : ι → K) := ∏ w : InfinitePlace K, (⨆ i, w (b i))^w.mult

private theorem arch_embeddings (b : ι → K) (e : ι ≃ (K →ₐ[ℚ] ℂ)) :
    ∏ j, (⨆ i, ‖e j (b i)‖) = arch b := by
  rw [Fintype.prod_equiv e _ (fun σ => ⨆ i, ‖σ (b i)‖) (fun _ => rfl)]
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ => ⨆ i, ‖σ (b i)‖)
    _ (fun _ => rfl)]
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ⨆ i, ‖φ (b i)‖)]
  unfold arch
  refine Finset.prod_congr rfl fun w _ => ?_
  have he (φ : K →+* ℂ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      (⨆ i, ‖φ (b i)‖) = ⨆ i, w (b i) := by rw [← (Finset.mem_filter.mp hφ).2]; rfl
  rw [Finset.prod_congr rfl he, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

private theorem discr_arch [DecidableEq ι] (b : ι → K) (hd : Fintype.card ι = finrank ℚ K) :
    ‖(algebraMap ℚ ℂ) (Algebra.discr ℚ b)‖ ≤
      ((finrank ℚ K:ℝ) ^ finrank ℚ K * arch b)^2 := by
  let e : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (hd.trans (AlgHom.card ℚ K ℂ).symm)
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e, norm_pow, ← arch_embeddings b e]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← hd]
  exact matrix_bound _ _ fun i j => Finite.le_ciSup (fun i => ‖e j (b i)‖) i

private theorem integral_height (u : ι → 𝓞 K) (hu : u ≠ 0) :
    arch (fun i => (u i:K)) =
      mulHeight (fun i => (u i:K)) * (Ideal.span (Set.range u)).absNorm := by
  have hn : (fun i => (u i:K)) ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    exact Function.ne_iff.mpr ⟨i,by simpa using hi⟩
  rw [NumberField.mulHeight_eq hn,mul_assoc,mul_comm _ ((Ideal.span (Set.range u)).absNorm:ℝ),
    NumberField.absNorm_mul_finprod_finitePlace_eq_one hu,mul_one]
  rfl

private theorem integral_bound [DecidableEq ι] (u : ι → 𝓞 K)
    (hd : Fintype.card ι = finrank ℚ K) (hu : u ≠ 0)
    (hne : Algebra.discr ℚ (fun i => (u i:K)) ≠ 0) :
    |(NumberField.discr K : ℝ)| ≤
      ((finrank ℚ K : ℝ) ^ finrank ℚ K * mulHeight (fun i => (u i:K)))^2 := by
  obtain ⟨m,hm,he⟩ := integral_discr u hd hu
  have hmn : m ≠ 0 := by
    intro hz
    exact hne (by rw [he,hz]; norm_num)
  have hm' : ((Ideal.span (Set.range u)).absNorm:ℝ) ≤ (m.natAbs:ℝ) :=
    by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hmn) hm
  have hb := discr_arch (fun i => (u i:K)) hd
  rw [he,map_mul,map_pow,norm_mul,norm_pow,integral_height u hu] at hb
  have hnorm (n : ℤ) : ‖algebraMap ℚ ℂ (n:ℚ)‖ = |(n:ℝ)| := by
    rw [map_intCast,Complex.norm_intCast]
  rw [hnorm,hnorm,← mul_assoc] at hb
  have hd' : |(m:ℝ)| = (m.natAbs:ℝ) := by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [hd'] at hb
  apply (mul_le_mul_iff_right₀ (pow_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hmn)) 2)).mp
  refine hb.trans ?_
  rw [← mul_pow,mul_comm (m.natAbs:ℝ)]
  gcongr

/-- The root discriminant is controlled by the projective height of
any basis of K over the rationals. -/
theorem discr_le_height [Nonempty ι] (b : ι → K)
    (hd : Fintype.card ι = finrank ℚ K) (hi : LinearIndependent ℚ b) :
    log (rootDiscr K) ≤
      2 * log (finrank ℚ K) + 2 * (logHeight b / (finrank ℚ K:ℝ)) := by
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) Finset.univ b
  choose u hu using fun i => hc i (Finset.mem_univ i)
  let z := algebraMap (𝓞 K) K c.val
  have hz : z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero c.property)
  have he : (fun i => (u i:K)) = z • b := by
    funext i
    have h := hu i
    rw [Algebra.smul_def] at h
    exact h
  have hli : LinearIndependent ℚ (fun i => (u i:K)) := by
    rw [he]
    exact hi.map' (LinearMap.mulLeft ℚ z) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hz))
  have hdn : Algebra.discr ℚ (fun i => (u i:K)) ≠ 0 := by
    simpa only [coe_basisOfLinearIndependentOfCardEqFinrank] using
      Algebra.discr_not_zero_of_basis ℚ (basisOfLinearIndependentOfCardEqFinrank hli hd)
  have hun : u ≠ 0 := by
    intro h
    exact hli.ne_zero (Classical.arbitrary ι) (by simp [h])
  have h := integral_bound u hd hun hdn
  rw [he,mulHeight_smul_eq_mulHeight _ hz] at h
  have hpos : 0 < |(NumberField.discr K : ℝ)| := by simpa using discr_ne_zero K
  have hr : 0 < (finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have hlog := log_le_log hpos h
  rw [log_pow,log_mul (pow_pos hr _).ne' (mulHeight_pos b).ne',log_pow,
    ← logHeight_eq_log_mulHeight] at hlog
  rw [rootDiscr_def, log_rpow (by simpa using discr_ne_zero K), Int.cast_abs,
    inv_mul_eq_div, div_le_iff₀ hr, add_mul, mul_assoc (2:ℝ) (_ / _), div_mul_cancel₀ _ hr.ne']
  push_cast at hlog
  linarith

end Schinzel.Critical
