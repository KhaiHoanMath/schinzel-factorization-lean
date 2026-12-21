module

public import Schinzel.ToricBox
public import Schinzel.ToricPowerBounds
public import Schinzel.SparseRadical
public import Schinzel.DetectWindow

@[expose] public section

/-!
# The critical locus of a reduced toric divisor

On a line having no short relation, the logarithmic derivative of
a squarefree polynomial is relatively prime to it in the *original*
Laurent ring. A common prime would have all its exponents of the
same weight. Their differences are short by additivity of widths.
-/

namespace Schinzel.Toric

open AddMonoidAlgebra

variable {K : Type*} [Field K] {s D : ℕ} {F A : Laurent K s} {w : Vec s}

theorem width_of_window (hw : A ∈ window K s D) : WidthBound (2*D) A := by
  intro v hv u hu
  apply Finset.sup_le
  intro i _
  have hv' := mem_window.mp hw v hv i
  have hu' := mem_window.mp hw u hu i
  rw [Pi.sub_apply]
  omega

theorem euler_window (hw : A ∈ window K s D) :
    euler (line w) A ∈ window K s D := by
  refine mem_window.mpr fun v hv => mem_window.mp hw _ ?_
  rw [Finsupp.mem_support_iff, euler_coeff] at hv
  exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hv)

private theorem euler_nondivisor [CharZero K]
    (hi : Irreducible F) (hw : WidthBound D F) (hr : NoShortRelation D w) :
    ¬ F ∣ euler (line w) F := by
  let ℓ := line w
  have hf := hi.ne_zero
  change ¬ F ∣ euler ℓ F
  rintro ⟨Q, hQ⟩
  have hsub : (F * Q).coeff.support ⊆ F.coeff.support := by
    rw [← hQ]
    intro v hv
    exact Finsupp.mem_support_iff.mpr fun hz ↦
      Finsupp.mem_support_iff.mp hv (by rw [euler_coeff, hz, mul_zero])
  obtain ⟨c, rfl⟩ := scalar_of_support_subset hf hsub
  have hval (v : Vec s) (hv : v ∈ F.coeff.support) : (ℓ v : K) = c := by
    have h := congrArg (fun P : Laurent K s ↦ P.coeff v) hQ
    change (euler ℓ F).coeff v = (F * single 0 c).coeff v at h
    rw [euler_coeff, coeff_mul_single_zero, mul_comm _ c] at h
    exact mul_right_cancel₀ (Finsupp.mem_support_iff.mp hv) h
  obtain ⟨v,hv⟩ := Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hf)
  have he : F = single v (F.coeff v) := by
    conv => lhs; rw [← AddMonoidAlgebra.sum_coeff_single F, Finsupp.sum]
    apply Finset.sum_eq_single_of_mem v hv
    intro u hu hne
    have he : ℓ u = ℓ v := Int.cast_injective ((hval u hu).trans (hval v hv).symm)
    have hz : line w (u-v) = 0 := by rw [map_sub,show line w u = line w v from he,sub_self]
    exact (hr _ (sub_ne_zero.mpr hne)
      (fun i => (inBox_radius _ i).trans (hw _ hu _ hv)) hz).elim
  exact hi.not_isUnit (he.symm ▸ monomial_unit v (Finsupp.mem_support_iff.mp hv))

theorem critical_relprime [CharZero K] (ha : A ≠ 0) (hsq : Squarefree A)
    (hw : WidthBound D A) (hr : NoShortRelation D w) :
    IsRelPrime A (euler (line w) A) := by
  let _ := laurent_ufd K s
  intro P hp hp'
  by_contra hnu
  obtain ⟨F,hi,hf⟩ := WfDvdMonoid.exists_irreducible_factor hnu
    (ne_zero_of_dvd_ne_zero ha hp)
  apply euler_nondivisor hi (hw.of_dvd ha (hf.trans hp)) hr
  have hd := hf.trans hp'
  obtain ⟨G,hg⟩ := hf.trans hp
  rw [hg,euler_mul] at hd
  rw [hg] at hsq
  apply (IsRelPrime.of_squarefree_mul hsq).dvd_of_dvd_mul_right
  exact (dvd_add_left (dvd_mul_right _ _)).mp hd

end Schinzel.Toric
