module

public import Schinzel.SaturatedGcd
public import Schinzel.Descent

@[expose] public section

/-!
# Using the dimension of the Newton polytope

The affine rank of a support is the rank of the lattice of its
differences. Consequently the plane theorem applies to a support
of rank two in any number of ambient variables.
-/

namespace Schinzel
open Module

variable {K : Type*} [Field K] {n r : ℕ}

theorem FullRank.finrank_supportDifferences {F : Laurent K n} (hr : FullRank F) :
    finrank ℤ (supportDifferences F) = n := by
  obtain ⟨B,hB,he⟩ := hr.basis_supportDifferences
  rw [← he,LinearMap.finrank_range_of_inj (f := B.vecMulLinear) (exponent_injective hB),
    finrank_pi,Fintype.card_fin]

private theorem support_rank_drop {F : Laurent K (n+1)} {U : Mat (n+1)}
    {Q : Laurent K n} (hu : IsUnit U.det) (ha : Associated F (pull U (extend Q))) :
    finrank ℤ (supportDifferences Q) ≤ finrank ℤ (supportDifferences F) := by
  have hpad (x) (hx : x ∈ Q.coeff.support) : pad n x ∈ (extend Q).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    change Q.coeff.mapDomain (pad n) (pad n x) ≠ 0
    rw [Finsupp.mapDomain_apply_of_injective (pad_injective n)]
    exact Finsupp.mem_support_iff.mp hx
  let f := (pad n).toIntLinearMap
  have h : (supportDifferences Q).map f ≤ supportDifferences (extend Q) := by
    unfold supportDifferences
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    rw [map_sub]
    exact Submodule.subset_span ⟨_,hpad x hx,_,hpad y hy,rfl⟩
  rw [supportDifferences_eq_of_associated_pull hu.ne_zero ha,
    ← (Submodule.equivMapOfInjective U.vecMulLinear (exponent_injective hu.ne_zero)
      (supportDifferences (extend Q))).finrank_eq,
    (Submodule.equivMapOfInjective f (pad_injective n) (supportDifferences Q)).finrank_eq]
  exact Submodule.finrank_mono h

theorem conclusion_of_support_rank_le [NumberField K] {F : Laurent K n}
    (H : ∀ s, s ≤ r → TheoremA K s)
    (hf : Irreducible F) (ht : NonTorsion F)
    (h : finrank ℤ (supportDifferences F) ≤ r) : Conclusion F := by
  induction n with
  | zero => exact (not_irreducible_zero_dim F hf).elim
  | succ n ih =>
    by_cases hr : FullRank F
    · exact H _ (hr.finrank_supportDifferences.symm.le.trans h) F hf ht
    obtain ⟨U,hu,Q,ha⟩ := rank_drop hf.ne_zero hr
    obtain ⟨hi,hq⟩ := descend_hypotheses hu ha hf ht
    have hQ := ih (irreducible_extend_iff.mp hi) (nonTorsion_of_extend hq)
      ((support_rank_drop hu ha).trans h)
    exact ⟨hQ.1.extend.change hu ha,fun _ hr' => (hr hr').elim⟩

theorem conclusion_of_plane [NumberField K] (H : TheoremA K 2)
    {F : Laurent K n} (hf : Irreducible F) (ht : NonTorsion F)
    (h : finrank ℤ (supportDifferences F) ≤ 2) : Conclusion F := by
  refine conclusion_of_support_rank_le (fun s hs => ?_) hf ht h
  interval_cases s
  · exact fun F hi => (not_irreducible_zero_dim F hi).elim
  · exact theoremA_one K
  · exact H

end Schinzel
