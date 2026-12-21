module

public import Schinzel.ArchPencilUniform

@[expose] public section

/-!
# The archimedean part of the rational ramification bound

At a retained relation the critical chart has cost at most a constant
times N / (log N)^5. Sum the charts, including every conjugate. The
only external inputs are the range lemma and the affine Witt theorem
with the same predicate on each number field.
-/

namespace Schinzel.Arch
open Real Finset Filter NumberField Witt.LineAtlas Critical.Chart FiniteContact
open scoped Matrix Classical

variable {m : ℕ} {F : Laurent ℚ (m+1)} {D : ℝ}

private theorem sum_by_charts {ι : Type*} {V : Finset (Mark ι)} {U : Finset (Chart ι)}
    {g : Mark ι → ℝ} {Y Z : ℝ} (hm : 0 < m) (hZ : 0 ≤ Z) (hu : U.card ≤ m)
    (hv : ∀ r ∈ V, r.chart ∈ U)
    (hs : ∀ q ∈ U, (m:ℝ)*(∑ r ∈ V with r.chart = q, g r)*Y ≤ Z) :
    (∑ r ∈ V, g r)*Y ≤ Z := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  rw [← sum_fiberwise_of_maps_to hv,← mul_assoc,mul_sum,sum_mul]
  refine (sum_le_sum hs).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hZ

variable (P : ∀ (L : Type) [Field L] [NumberField L], RangePredicate L)
  (hP : ∀ (L : Type) [Field L] [NumberField L], RangeTop (P L))
  (hW : ∀ (L : Type) [Field L] [NumberField L], AffineTheorem (P L))

include hP hW

theorem omissionCost_of_witt (hm : 2 ≤ m+1) (F : Laurent ℚ (m+1)) : OmissionCost F := by
  let d := 7*(32^18:ℕ)+6
  let K := max 2 (max (↑(d*m+1:ℕ):ℝ) ((m:ℝ)*areaConstant F))
  have hK : 2 ≤ K := le_max_left _ _
  obtain ⟨R,hR,hcharts⟩ := omission_charts F
  let A := archConstant F.coeff.support F.coeff K R
  let W := wittConstant (m+1) F.coeff.support F.coeff R
  have hsep : Outside (fun a => Generic (collisionSet F) a) := ⟨collisionSet F,fun _ h => h⟩
  have hdecay := outside_radius hm (eventually_decay m A W K hK)
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := outside_radius hm (ht.eventually (eventually_ge_atTop 1))
  refine ⟨d,K,by decide,hK,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),
    (hsep.and ((outside_radius hm hcharts).and (hdecay.and hlarge))).mono ?_⟩
  rintro a ⟨ha,hc,he,hQ⟩ _ V ⟨B,C,p,hi,h₁,h₂,hp,hs,hv⟩
  have hb : OmissionBasis a B C := ⟨hi,h₁,h₂,p,hp,hs⟩
  let U := (retained B (cutoff (radius a) d)).image (dualChart B C p)
  have hu : U.card ≤ m := card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have hz : 0 ≤ K * radius a := mul_nonneg (by linarith only [hK]) (Nat.cast_nonneg _)
  refine sum_by_charts (by omega) hz hu (fun r hr => ((hv r).mp hr).1) ?_
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  obtain ⟨U'⟩ := hc hb rfl i
  have hl : (log (radius a))^d ≤ (radius (B i.succ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (mem_filter.mp hi).2)
  refine le_trans ?_ (he _ hl)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (pow_nonneg (zero_le_one.trans hQ) _)
  refine omitted_sum P hP hW U' hR (support_separated F ha)
    (q := dualChart B C p i) rfl ?_ hK
  intro r
  rw [mem_filter,hv]
  constructor
  · exact fun h => ⟨h.2,h.1.2⟩
  · exact fun h => ⟨⟨h.1.symm ▸ hq,h.2⟩,h.1⟩

theorem archimedeanLoss_of_witt (hm : 2 ≤ m+1)
    (hf : F ≠ 0) (hfull : FullRank F) (hD : 0 ≤ D) : ArchimedeanLoss F D :=
  (omissionCost_of_witt P hP hW hm F).archimedeanLoss hm hf hfull hD

end Schinzel.Arch
