module

public import Schinzel.ArchColumn
public import Schinzel.ArchArithmetic

@[expose] public section

/-!
# Assembling an analytic frame from an integral dual basis

The set I consists of the rows retained for the critical-point
estimates. A short integer vector annihilating all the other rows
gives the coefficients used in the analytic frame.
-/

namespace Schinzel.Arch
open Real Finset Matrix
open scoped Matrix Classical

variable {m : ℕ} {B C : Mat (m+1)} {p : Fin (m+1)} {I : Finset (Fin m)}
variable {F : Laurent ℚ (m+1)} {e : Vec (m+1)} {E H Z : ℝ}
variable {V : Finset (Mark (Vec (m+1)))}

theorem frame_of_dual (h : B*C = 1) (hn : 0 < radius (C.col 0))
    (hb : (∏ j : Fin m, radius (B j.succ)) ≤ 2^(m*(m-1)/2)*radius (C.col 0))
    (hp : (C p 0).natAbs = radius (C.col 0))
    (hs : ∀ i : Fin m, (C p i.succ).natAbs ≤ radius (C.col 0))
    (hI : ∀ i ∉ I, (B *ᵥ e) i.succ = 0)
    (he : 0 ≤ E) (hshort : lineSize F * radius e ≤ exp E)
    (hw : (1 + m * ((m+1:ℕ):ℝ)) * radius e < exp E)
    (hwidth : ((2^(m*(m-1)/2)*radius (C.col 0):ℕ):ℝ) ≤ exp H)
    (hindex : lineSize F * ((minorConstant m + radius (C.col 0):ℕ):ℝ) ≤ exp H)
    (hfreq : lineSize F * minorConstant m ≤ Z)
    (hcover : ∀ i ∈ I, ∀ R : Mark (Vec (m+1)), R.chart = dualChart B C p i →
      R.Critical F.coeff.support (line (C.col 0)) (coefficients F) → R ∈ V) :
    ∃ fr : Frame F.coeff.support (line (C.col 0)) (line e) (coefficients F)
      (radius (C.col 0)) Z H E V, fr.charts = I.image (dualChart B C p) := by
  have hi := dual_injective h p
  let w := Function.extend (dualChart B C p) (dualWeight B e) 0
  have hwe (i : Fin m) : w (dualChart B C p i) = dualWeight B e i := hi.extend_apply _ _ _
  have hl (i : Fin m) : (radius (B i.succ):ℝ) ≤ exp H :=
    (Nat.cast_le.mpr (width_bound h hb i)).trans hwidth
  refine ⟨⟨I.image (dualChart B C p),horizontalWeight C p e (radius (C.col 0)),w,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · rw [sum_image hi.injOn]
    simp_rw [hwe]
    exact (weight_bound h hp hn e I).trans_lt hw
  · intro v _
    rw [sum_image hi.injOn]
    simp_rw [hwe]
    exact dual_split h (by omega) hn.ne' e v I hI
  · intro v hv
    rw [posLog_eq_log_max_one (norm_nonneg _)]
    apply (log_le_iff_le_exp (lt_max_of_lt_left zero_lt_one)).mpr
    refine max_le (one_le_exp_iff.mpr he) ?_
    rw [Int.norm_eq_abs,← Complex.norm_intCast,exponent_norm]
    exact (exponent_bound e v hv).trans hshort
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact (dual_offset hp hn hs B i).trans (hl i)
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    simpa only [dualChart,Complex.norm_natCast] using hl i
  · intro q hq v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    change ‖((line (C.col i.succ) v):ℂ)‖ ≤ _
    rw [exponent_norm]
    exact (exponent_bound _ _ hv).trans
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (column_bound h hb hp rfl hn hs i)) (lineSize_nonneg _)).trans hindex)
  · intro q hq v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact (frequency_bound h hp hn hb i hv).trans hfreq
  · intro q hq
    obtain ⟨i,hI,rfl⟩ := mem_image.mp hq
    exact hcover i hI

end Schinzel.Arch
