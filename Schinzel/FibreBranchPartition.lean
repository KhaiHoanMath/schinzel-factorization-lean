module

public import Schinzel.FibreBranchDiscs
public import Schinzel.FibreBranchPlane

@[expose] public section

/-!
# A full period of bounded branches

The product LwM is one. The coefficient height bound H includes the
factor [K : ℚ] from the chosen embedding. The total number of omitted
branches is at most (16512 + 1024 H) n L, independently of the number
of intervals, of the degree of G in y and of the order of the cover.
-/

namespace Schinzel
open Polynomial Real Metric
open scoped Classical

private theorem branch_constant {n L : ℕ} {h H w M : ℝ} (hd : 0 < n) (hw : 0 < w)
    (hm : (L : ℝ) * w * M = 1) (hM : 1 ≤ M) (hH : 0 ≤ H) (hheight : h ≤ H) :
    ((32 * ((4 * n - 1) * L) : ℕ) : ℝ) +
      16 * (32 : ℕ) * (4 * (L * (8*w)) + 2 * h) * L ≤ (16512 + 1024 * H) * n * L := by
  have hh : (L : ℝ) * w ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) hM).trans_eq hm
  have h₁ : ((32 * ((4 * n - 1) * L) : ℕ) : ℝ) ≤ 128 * (n : ℝ) * L := by
    exact_mod_cast (show (32 * ((4*n - 1)*L) : ℕ) ≤ 128*n*L from by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega))
  have h₂ : 16 * (32 : ℕ) * (4 * (L * (8*w)) + 2 * h) ≤ (16384 + 1024 * H) * n := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hd
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hn)
    norm_num
    linarith only [hh, hheight]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg L))).trans_eq ?_
  ring

/-- A partition and a family of nonvanishing roots on each enlarged
disc, under the first-cover hypothesis of Section 4.4. -/
theorem bounded_fibre_partition {K : Type*} [Field K] [NumberField K]
    {F G : Polynomial (K[X])} {L B : ℕ} {w M H : ℝ}
    (ψ : K →+* ℂ) (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hdvd : F ∣ G) (hx : ¬ C X ∣ F) (h₀ : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree)
    (hi : Irreducible (bivariateLaurent (coverPoly (B % 1) 1 F)))
    (hw : 0 < w) (hπ : 8*w ≤ π) (hm : (L : ℝ) * w * M = 1) (hM : 1 ≤ M)
    (hH : 0 ≤ H) (hheight : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ H) :
    ∃ (J : ℕ) (d : ℝ) (b : ℕ → ℕ), 0 < J ∧ J*d = 2*π ∧ w ≤ d ∧ d ≤ 2*w ∧
      (∀ i < J, b i ≤ F.natDegree ∧
        BoundedFibreSections (F.map (mapRingHom ψ)) (fibreDiscCenter d i) w M
          (F.natDegree - b i)) ∧
      ((∑ i ∈ Finset.range J, b i : ℕ) : ℝ) ≤ (16512 + 1024 * H) * F.natDegree * L := by
  obtain ⟨J, d, hJ, he, hd₁, hd₂⟩ := fibre_interval_partition hw hπ
  have hcen := fibreDiscCenter_mem (hw.le.trans hd₁) he
  have hov (x : ℂ) : ((Finset.range J).filter fun i =>
      x ∈ fibreExp '' ball (fibreDiscCenter d i) (8*w)).card ≤ 32 :=
    fibre_exp_overlap _ _ hπ hcen (fibreDiscCenter_overlap J hw hd₁) x
  obtain ⟨b, hb, hcost⟩ := bounded_fibre_sections_plane ψ hg hL hdvd hx h₀ hd hi hw hπ hm
    (Finset.range J) (fibreDiscCenter d) hcen hov
  exact ⟨J, d, b, hJ, he, hd₁, hd₂, fun i _ => hb i,
    hcost.trans (branch_constant hd hw hm hM hH hheight)⟩

end Schinzel
