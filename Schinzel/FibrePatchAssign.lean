module

public import Schinzel.FibrePatchPlane
public import Schinzel.FibrePatchScales
public import Schinzel.GridEquationIndex

@[expose] public section

/-!
# A simultaneous assignment to distinct roots

The first cyclic cover gives an analytic family on a common partition.
Solving one logarithmic equation for every retained grid point assigns
distinct roots of the plane specialization. The patch, label and angle
are chosen once, before considering the other cyclic covers.
-/

namespace Schinzel.Grid
open Polynomial Real

theorem assign_grid_plane {K : Type*} [Field K] [NumberField K]
    {F G : Polynomial (K[X])} {L B : ℕ} [NeZero B] {M H : ℝ}
    (ψ : K →+* ℂ) (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hdvd : F ∣ G) (hx : ¬ C X ∣ F) (h₀ : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree)
    (hi : Irreducible (bivariateLaurent (coverPoly (B % 1) 1 F)))
    (hLpos : 0 < L) (hM : 12 ≤ M) (hB : (L:ℝ)*M^6 ≤ B)
    (hH : 0 ≤ H) (hheight : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ H) :
    let w := 1 / ((L:ℝ)*M)
    let u := w / M^2
    let η := u/M
    ∃ (J P : ℕ) (d e : ℝ) (b : ℕ → ℕ) (g : Fin J × Fin P → Fin F.natDegree → ℂ → ℂ)
      (S : Finset (Fin F.natDegree × ZMod B)) (p : S → Fin J × Fin P) (t : S → ℂ),
      (1 - patchLossConstant H * (1/M)) * F.natDegree * B ≤ (S.card : ℝ) ∧
      GridAssignment (F.map (mapRingHom ψ)) b d e η η g S p t ∧
      PatchLogs (F.map (mapRingHom ψ)) b d e (3*u) w M g ∧
      0 < J ∧ 0 < P ∧ J*d = 2*π ∧ P*e = d ∧ w ≤ d ∧ d ≤ 2*w ∧ u ≤ e ∧ e ≤ 2*u := by
  intro w u η
  have hs : PatchScales L B M w u η := patch_scales hLpos hM hB
  obtain ⟨J, P, d, e, b, hJ, hP, hj, hde, hd₁, hd₂, he₁, he₂, hsec, hcard⟩ :=
    patch_grid_plane ψ hg hL hdvd hx h₀ hd hi hs.pos hs.small hs.weight hs.one_le
      hH hheight hs.patch_pos hs.patch_le hs.margin_pos.le hs.coarse_loss hs.degree_loss
      hs.boundary_loss hs.patch_loss
  have hη : η < 4*η := by linarith only [hs.margin_pos]
  have hr : e / 2 + η ≤ 3*u := by linarith only [hs.margin_le, he₂, hs.patch_pos]
  obtain ⟨g, p, t, hlog, hassign⟩ :=
    assign_patch_grid B (hs.patch_pos.trans_le he₁) hde hj hd₂ hs.pos
      (zero_lt_one.trans_le hs.one_le) hs.radius hs.oscillation hs.margin_pos.le hη hr
      hs.contraction hs.margin (fun i hi' => (hsec i hi').2)
  exact ⟨J, P, d, e, b, g, _, p, t, hcard, hassign, hlog, hJ, hP, hj, hde, hd₁, hd₂, he₁, he₂⟩

end Schinzel.Grid
