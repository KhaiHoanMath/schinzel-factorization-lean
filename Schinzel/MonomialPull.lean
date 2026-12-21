module

public import Schinzel.MonomialLine

@[expose] public section

/-!
# A single term modulo p after pullback

A nonsingular integral matrix acts injectively on the exponent lattice.
Thus the coefficients are unchanged. Every vertex of the transformed
support comes from a vertex, by composing its exposing weight with the
matrix on exponents.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra

variable {n p : ℕ} {F : Laurent ℤ n} {B : Mat n}

/-- Pull back a Laurent polynomial while retaining integral coefficients. -/
def integralPull (B : Mat n) : Laurent ℤ n →+* Laurent ℤ n :=
  mapDomainRingHom ℤ B.vecMulLinear.toAddMonoidHom

theorem rational_pull (B : Mat n) (F : Laurent ℤ n) :
    rational (integralPull B F) = pull B (rational F) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom
    (algebraMap ℤ ℚ) B.vecMulLinear.toAddMonoidHom) F

/-- Both the unique surviving term and the square-divisibility condition
on vertex coefficients persist under nonsingular monomial substitutions. -/
theorem MonomialAt.pull (h : MonomialAt F p) (hB : B.det ≠ 0) :
    MonomialAt (integralPull B F) p := by
  let f := B.vecMulLinear.toAddMonoidHom
  have hf : Function.Injective f := exponent_injective hB
  have hc (u : Vec n) : (integralPull B F).coeff (f u) = F.coeff u := by
    change F.coeff.mapDomain f (f u) = _
    exact Finsupp.mapDomain_apply_of_injective hf _ _
  have hm (u : Vec n) (hu : u ∈ F.coeff.support) :
      f u ∈ (integralPull B F).coeff.support := by
    rw [Finsupp.mem_support_iff, hc]
    exact Finsupp.mem_support_iff.mp hu
  have hs (v : Vec n) (hv : v ∈ (integralPull B F).coeff.support) :
      ∃ u ∈ F.coeff.support, f u = v := by
    change v ∈ (F.coeff.mapDomain f).support at hv
    exact Finset.mem_image.mp (Finsupp.mapDomain_support hv)
  refine ⟨h.prime, ?_, ?_⟩
  · obtain ⟨u, hu, hp, hall⟩ := h.single
    refine ⟨f u, hm u hu, by rwa [hc], ?_⟩
    intro v hv hne
    obtain ⟨w, hw, rfl⟩ := hs v hv
    rw [hc]
    exact hall w hw (ne_of_apply_ne f hne)
  · rintro v ⟨hv, ℓ, hℓ⟩
    obtain ⟨u, hu, rfl⟩ := hs v hv
    rw [hc]
    refine h.vertices u ⟨hu, ℓ.comp f, ?_⟩
    intro w hw hne
    exact hℓ _ (hm w hw) (hf.ne hne)

end Schinzel
