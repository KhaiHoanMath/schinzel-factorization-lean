module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Schinzel.FibreBranchSelection
public import Schinzel.FibreResultantPlane

@[expose] public section

/-!
# The two branch exclusions on the primitive plane curve

A family of discs with overlap D in the x-plane loses at most
D (4n − 1) L branches at singular fibres. The second loss, for large
absolute logarithms, depends only on the coefficient height of the
ambient equation G. These two bounds hold for the same choice of
branches, independently of the order of the cyclic cover.
-/

namespace Schinzel
open Polynomial Real Set Metric
open scoped Classical

theorem bounded_fibre_sections_plane {K ι : Type*} [Field K] [NumberField K]
    {F G : Polynomial (K[X])} {L B D : ℕ} {w M : ℝ}
    (ψ : K →+* ℂ) (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hdvd : F ∣ G) (hx : ¬ C X ∣ F) (h₀ : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree)
    (hi : Irreducible (bivariateLaurent (coverPoly (B % 1) 1 F)))
    (hw : 0 < w) (hπ : 8*w ≤ π) (hm : (L : ℝ) * w * M = 1)
    (T : Finset ι) (c : ι → ℂ)
    (hcen : ∀ i ∈ T, (c i).re ∈ Icc 0 (2*π) ∧ (c i).im = 0)
    (hov : ∀ x, (T.filter fun i => x ∈ fibreExp '' ball (c i) (8*w)).card ≤ D) :
    ∃ b : ι → ℕ, (∀ i, b i ≤ F.natDegree ∧
      BoundedFibreSections (F.map (mapRingHom ψ)) (c i) w M (F.natDegree - b i)) ∧
      ((∑ i ∈ T, b i : ℕ) : ℝ) ≤
        ((D * ((4 * F.natDegree - 1) * L) : ℕ) : ℝ) +
          16 * D * (4 * (L * (8*w)) + 2 * (Module.finrank ℚ K * planeCoefficientHeight G)) * L := by
  let U := fun i => ball (c i) (8*w)
  have ha (i) : AnalyticOnNhd ℂ fibreExp (U i) := by
    intro t _
    exact (analyticAt_id.mul analyticAt_const).cexp'
  obtain ⟨b, hb, hsum⟩ := fibre_sections_plane ψ hg hL hdvd hx h₀ hd hi T U fibreExp
    (fun _ => isOpen_ball) (fun _ => convex_ball _ _)
    (fun i => ⟨c i, mem_ball_self (by positivity)⟩) ha
    (fun i => fibre_exp_injOn (c i) hπ) hov
  have hov' (z : ℂ) : (T.filter fun i => z ∈ ball (c i) (8*w)).card ≤ D := by
    refine (Finset.card_le_card ?_).trans (hov (fibreExp z))
    intro i hi
    obtain ⟨ht, hz⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨ht, z, hz, rfl⟩
  obtain ⟨d, hds, hcost⟩ := bounded_fibre_family ψ hg hL hdvd hw hπ hm T c
    (fun i => F.natDegree - b i) hcen hov' (fun i => (hb i).2)
  refine ⟨fun i => b i + d i, ?_, ?_⟩
  · intro i
    have hb' := (hb i).1
    have hd' := (hds i).1
    dsimp only
    rw [← Nat.sub_sub]
    exact ⟨by omega, (hds i).2⟩
  · rw [Finset.sum_add_distrib, Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr hsum) hcost

end Schinzel
