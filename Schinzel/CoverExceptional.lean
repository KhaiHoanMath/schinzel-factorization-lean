module

public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Identically vanishing fibres

The exceptional set is cut out already by a single nonzero coefficient
of G in the second variable. Its cardinality is bounded independently
of the extension over which we list the roots.
-/

namespace Schinzel
open Polynomial

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    {G : Polynomial (K[X])} {L : ℕ}

theorem exceptional_fibre_count (E : Type*) [Field E] [Algebra K E]
    (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L) :
    {x : E | G.map (aeval x).toRingHom = 0}.Finite ∧
      {x : E | G.map (aeval x).toRingHom = 0}.ncard ≤ L := by
  obtain ⟨i, hi⟩ := support_nonempty.mpr hg
  have h : {x : E | G.map (aeval x).toRingHom = 0} ⊆ (G.coeff i).rootSet E := by
    intro x hx
    apply (mem_rootSet_of_ne (mem_support_iff.mp hi)).mpr
    have hz := congrArg (fun p : E[X] => p.coeff i) (show G.map (aeval x).toRingHom = 0 from hx)
    change (aeval x).toRingHom (G.coeff i) = 0
    simpa only [coeff_map, coeff_zero] using hz
  exact ⟨((G.coeff i).rootSet_finite E).subset h,
    (Set.ncard_le_ncard h ((G.coeff i).rootSet_finite E)).trans
      (((G.coeff i).ncard_rootSet_le E).trans (hL i))⟩

/-- At most L entries of a list of distinct roots can be exceptional. -/
theorem exceptional_fibre_indices (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (z : ι → E) (hz : Function.Injective z) (s : Finset ι)
    (hs : ∀ i ∈ s, G.map (aeval (z i)).toRingHom = 0) : s.card ≤ L := by
  classical
  obtain ⟨hf, hc⟩ := exceptional_fibre_count E hg hL
  have hin : ↑(s.image z) ⊆ {x : E | G.map (aeval x).toRingHom = 0} := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hs i hi
  simpa only [Set.ncard_coe_finset, Finset.card_image_of_injective _ hz] using
    (Set.ncard_le_ncard hin hf).trans hc

end Schinzel
