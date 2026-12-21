module

public import Schinzel.FibreResultantOverlap

@[expose] public section

/-!
# Equal intervals and their image discs

We partition a period into J intervals of common length d. In the
parameter plane at most sixteen discs meet any point, as the centres
are spaced by at least w and the discs are open of radius 8w. Passing
to the punctured plane costs a factor of at most two.
-/

namespace Schinzel
open Real Metric Set
open scoped Classical

noncomputable def fibreDiscCenter (d : ℝ) (i : ℕ) : ℂ := (((i : ℝ) + 1/2) * d : ℝ)

variable {J : ℕ} {d w : ℝ}

theorem fibre_interval_partition (hw : 0 < w) (hπ : 8*w ≤ π) :
    ∃ (J : ℕ) (d : ℝ), 0 < J ∧ J*d = 2*π ∧ w ≤ d ∧ d ≤ 2*w := by
  let J := ⌊2 * π / w⌋₊
  have hl : (J : ℝ) ≤ 2 * π / w := Nat.floor_le (by positivity)
  have hu : 2 * π / w < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpos : 1 ≤ (J : ℝ) := by
    have hh : (2 : ℝ) ≤ 2 * π / w := (le_div_iff₀ hw).mpr (by linarith)
    linarith
  have hp : 0 < (J : ℝ) := lt_of_lt_of_le zero_lt_one hpos
  refine ⟨J, 2 * π / J, Nat.cast_pos.mp hp, mul_div_cancel₀ _ hp.ne', ?_, ?_⟩
  · rw [le_div_iff₀ hp, mul_comm]
    exact (le_div_iff₀ hw).mp hl
  · rw [div_le_iff₀ hp]
    have hu' := (div_lt_iff₀ hw).mp hu
    have hw' := mul_le_mul_of_nonneg_right hpos hw.le
    linarith

theorem fibreDiscCenter_mem (hd : 0 ≤ d) (he : J*d = 2*π)
    (i : ℕ) (hi : i ∈ Finset.range J) :
    (fibreDiscCenter d i).re ∈ Icc 0 (2*π) ∧ (fibreDiscCenter d i).im = 0 := by
  simp only [fibreDiscCenter, Complex.ofReal_re, Complex.ofReal_im]
  have h : (i : ℝ) + 1 ≤ J := by exact_mod_cast (Finset.mem_range.mp hi : i + 1 ≤ J)
  exact ⟨⟨by positivity, (mul_le_mul_of_nonneg_right (by linarith : (i:ℝ) + 1/2 ≤ J)
    hd).trans_eq he⟩, trivial⟩

theorem fibreDiscCenter_overlap (J : ℕ) (hw : 0 < w) (hd : w ≤ d) (z : ℂ) :
    ((Finset.range J).filter fun i => z ∈ ball (fibreDiscCenter d i) (8*w)).card ≤ 16 := by
  let S := (Finset.range J).filter fun i => z ∈ ball (fibreDiscCenter d i) (8*w)
  change S.card ≤ 16
  by_cases hs : S.Nonempty
  · let k := S.min' hs
    have hk : k ∈ S := S.min'_mem hs
    have hsub : S ⊆ Finset.Ico k (k+16) := by
      intro i hi
      refine Finset.mem_Ico.mpr ⟨S.min'_le i hi, ?_⟩
      have hdist (a : ℕ) (ha : a ∈ S) : dist z (fibreDiscCenter d a) < 8*w :=
        mem_ball.mp (Finset.mem_filter.mp ha).2
      have hh' := (dist_triangle (fibreDiscCenter d i) z (fibreDiscCenter d k)).trans_lt
        (add_lt_add (show dist (fibreDiscCenter d i) z < 8*w by
          rw [dist_comm]; exact hdist i hi) (hdist k hk))
      rw [dist_eq_norm] at hh'
      have h := (Complex.re_le_norm _).trans_lt hh'
      simp only [Complex.sub_re, fibreDiscCenter, Complex.ofReal_re] at h
      by_contra! hbad
      have h' : (k:ℝ) + 16 ≤ i := by exact_mod_cast hbad
      have hh := mul_le_mul_of_nonneg_right h' (hw.le.trans hd)
      linarith
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty]
    exact Nat.zero_le _

end Schinzel
