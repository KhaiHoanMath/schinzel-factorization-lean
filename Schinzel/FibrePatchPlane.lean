module

public import Schinzel.FibrePatchSize
public import Schinzel.FibreBranchPartition

@[expose] public section

/-!
# A common grid of labelled patches on the plane equation

The set of label–angle pairs is chosen before introducing the cover
of order q. Its size is controlled solely by the ambient height and
the four relative errors in the choice of scales.
-/

namespace Schinzel.Grid
open Polynomial Real

noncomputable def patchLossConstant (H : ℝ) : ℝ :=
  2 * (16512 + 1024 * H) + 8 + 4 * π

theorem patch_grid_plane {K : Type*} [Field K] [NumberField K]
    {F G : Polynomial (K[X])} {L B : ℕ} [NeZero B] {w M H u η ε : ℝ}
    (ψ : K →+* ℂ) (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hdvd : F ∣ G) (hx : ¬ C X ∣ F) (h₀ : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree)
    (hi : Irreducible (bivariateLaurent (coverPoly (B % 1) 1 F)))
    (hw : 0 < w) (hπ : 8*w ≤ π) (hm : (L : ℝ) * w * M = 1) (hM : 1 ≤ M)
    (hH : 0 ≤ H) (hheight : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ H)
    (hu : 0 < u) (huw : u ≤ w) (hη : 0 ≤ η)
    (hlw : L*w ≤ ε) (hl : (L:ℝ) ≤ B*ε) (hηu : η ≤ ε*u) (hbu : 1 ≤ B*ε*u) :
    ∃ (J P : ℕ) (d e : ℝ) (b : ℕ → ℕ),
      0 < J ∧ 0 < P ∧ J*d = 2*π ∧ P*e = d ∧ w ≤ d ∧ d ≤ 2*w ∧ u ≤ e ∧ e ≤ 2*u ∧
      (∀ i < J, b i ≤ F.natDegree ∧
        BoundedFibreSections (F.map (mapRingHom ψ)) (fibreDiscCenter d i) w M
          (F.natDegree - b i)) ∧
      (1 - patchLossConstant H * ε) * F.natDegree * B ≤
        ((patchGridPairs B J P F.natDegree b d e η).card : ℝ) := by
  obtain ⟨J, d, b, hJ, hj, hd₁, hd₂, hsec, hb⟩ :=
    bounded_fibre_partition ψ hg hL hdvd hx h₀ hd hi hw hπ hm hM hH hheight
  obtain ⟨P, e, hP, hde, he₁, he₂⟩ := refine_patches hu (huw.trans hd₁)
  refine ⟨J, P, d, e, b, hJ, hP, hj, hde, hd₁, hd₂, he₁, he₂, hsec, ?_⟩
  exact patchGridPairs_card F.natDegree b (hw.trans_le hd₁) hw hd₂ hu hη he₁ hde hj
    (by positivity : 0 ≤ 16512 + 1024 * H) hb hlw hl hηu hbu

end Schinzel.Grid
