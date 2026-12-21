module

public import Schinzel.ArchCutoff
public import Schinzel.ArchWitt

@[expose] public section

/-!
# Critical omission and the archimedean estimate

The only remaining estimate in this reduction is an arithmetic sum on
the exact critical locus for a normalized basis. In particular there is
no analytic graph, zero-counting or frame-existence hypothesis.
-/

namespace Schinzel.Arch
open Real Filter

variable {m : ℕ} {F : Laurent ℚ (m+1)} {D : ℝ}

def OmissionCost (F : Laurent ℚ (m+1)) : Prop :=
  ∃ (d : ℕ) (K : ℝ), 4 ≤ d ∧ 2 ≤ K ∧ (↑(d*m+1:ℕ):ℝ) ≤ K ∧
    (m:ℝ) * areaConstant F ≤ K ∧
    Outside (fun u => coordGcd u = 1 →
      ∀ V, OmissionLocus F u (cutoff (radius u) d) V →
        (∑ R ∈ V, R.cost F.coeff.support (line u) (coefficients F)
          (K*log (radius u))) * (log (radius u))^3 ≤ K*radius u)

theorem OmissionCost.uniform (h : OmissionCost F) (hm : 2 ≤ m+1) : UniformFrames F := by
  obtain ⟨d,K,hd,hK,hK',harea,hcost⟩ := h
  let Z := max (lineSize F) (lineSize F * minorConstant m)
  have hsep : Outside (fun a => Generic (collisionSet F) a) := ⟨collisionSet F,fun _ h => h⟩
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := outside_radius hm (ht.eventually (eventually_ge_atTop 1))
  have hnat := outside_radius hm (eventually_ge_atTop 1)
  have hshort := outside_radius hm (eventually_short m d (lineSize_nonneg F) hK')
  have hw := outside_radius hm (eventually_short m d
    (show (0:ℝ) ≤ 1 + m * ((m+1:ℕ):ℝ) by positivity) hK')
  have hwidth := outside_radius hm (eventually_linear ((↑(2^(m*(m-1)/2):ℕ)):ℝ) hK)
  have hindex := outside_radius hm (eventually_linear (lineSize F * ((minorConstant m:ℝ)+1)) hK)
  refine ⟨Z,K,le_max_left _ _,hK,
    (hcost.and (hsep.and (hlarge.and (hnat.and (hshort.and (hw.and (hwidth.and hindex))))))).mono ?_⟩
  rintro u ⟨hcost,hgen,hQ,hn,hs,hweight,hwidth,hindex⟩ hcop
  have hn' : 1 ≤ (radius u:ℝ) := by exact_mod_cast hn
  have hL : (log (radius u))^4 ≤ (cutoff (radius u) d:ℝ) :=
    (pow_le_pow_right₀ hQ hd).trans (Nat.le_ceil _)
  have hwidth' : ((2^(m*(m-1)/2)*radius u:ℕ):ℝ) ≤ exp (K*log (radius u)) := by
    rw [Nat.cast_mul]
    exact hwidth
  have hindex' : lineSize F * ((minorConstant m + radius u:ℕ):ℝ) ≤ exp (K*log (radius u)) := by
    rw [Nat.cast_add]
    refine le_trans ?_ hindex
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (lineSize_nonneg F)
    rw [add_mul,one_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hn') le_rfl
  obtain ⟨V,e,he,hfr,hv,hc,hw⟩ := construct_frame hcop hn hgen (zero_lt_one.trans_le hQ)
    hL (mul_nonneg (by linarith) (log_nonneg hQ)) hs.le hweight hwidth' hindex'
    (show lineSize F * minorConstant m ≤ Z from le_max_right _ _) harea
  exact ⟨V,e,he,hfr,hc,hw,hcost hcop V hv⟩

theorem OmissionCost.archimedeanLoss (h : OmissionCost F) (hm : 2 ≤ m+1)
    (hf : F ≠ 0) (hfull : FullRank F) (hD : 0 ≤ D) : ArchimedeanLoss F D :=
  (h.uniform hm).archimedeanLoss hm hf hfull hD

end Schinzel.Arch
