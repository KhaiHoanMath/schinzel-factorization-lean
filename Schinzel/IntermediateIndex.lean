module

public import Schinzel.IntermediateHermite
public import Schinzel.IntermediateModulus
public import Schinzel.StableResidue
public import Schinzel.FibreWidth

@[expose] public section

/-!
# Reduction of a failed specialization to bounded index

A failed pullback through a full-rank lattice remains a failure on
adjoining the modulus lattice. Choose a bounded triangular basis
there. If the original equation already fails, the identity suffices.
Applied to a factor of a rectangular pullback, this bounds all entries
by a polynomial in the size of the saturated basis.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {n r A e : ℕ} {K : Type*} [Field K] {G : Laurent K r} {B : Mat r}

/-- The arbitrary-index matrix factors through a bounded matrix
with exactly the same factor count. -/
theorem CountComparison.bounded_enlargement (hc : CountComparison G e) (he : 0 < e)
    (hg : G ≠ 0) (hB : B.det ≠ 0) :
    ∃ C D : Mat r, C.det ≠ 0 ∧ D.det ≠ 0 ∧ B = C*D ∧ entryBound e C ∧
      C.mulVecLin.range = B.mulVecLin.range ⊔ multiples r e ∧
      factorCount (pull B G) = factorCount (pull C G) := by
  obtain ⟨C,hC,heq,hc'⟩ := bounded_modulus_basis (L := B.mulVecLin.range ⊔ multiples r e)
    he le_sup_right
  obtain ⟨D,hD⟩ := exists_mul_of_range_le
    (show B.mulVecLin.range ≤ C.mulVecLin.range by rw [heq]; exact le_sup_left)
  refine ⟨C,D,hC,?_,hD,hc',heq,hc.eq_of_enlargement hg hB heq.symm⟩
  rw [hD,det_mul] at hB
  exact right_ne_zero_of_mul hB

lemma chartPull_factor_box {F : Laurent K n} {V : Rect n r}
    (hv : entryBound A V) (h : chartPull V F ≠ 0) (hd : G ∣ chartPull V F) :
    ∀ v ∈ G.coeff.support, ∀ w ∈ G.coeff.support, inBox (sectionConstant F * A) (v-w) := by
  have hs : ∀ v ∈ G.coeff.support, ∀ w ∈ G.coeff.support, radius (v-w) ≤ sectionConstant F*A := by
    apply support_radius_of_dvd h hd
    intro v hv' w hw
    exact Finset.sup_le fun i _ => (chartPull_width F V v hv' w hw i).trans
      (Nat.mul_le_mul_left _ (Finset.sup_le fun j _ => hv j i))
  intro v hv' w hw i
  exact (inBox_radius (v-w) i).trans (hs v hv' w hw)

theorem chartPull_modulus_bound {F : Laurent K n} {V : Rect n r} (hr : 2 ≤ r)
    (hv : entryBound A V) (h : chartPull V F ≠ 0) (hd : G ∣ chartPull V F)
    (hg : FullRank G) :
    modulus hg ≤ r.factorial * (sectionConstant F * A)^r :=
  modulus_bound hr hg (chartPull_factor_box hv h hd)

variable [CharZero K]

/-- Any failure of a full-rank matrix specialization has a larger
witnessing lattice with controlled basis size. -/
theorem bounded_failed_pull (hr : 2 ≤ r) (hg : FullRank G)
    (hB : B.det ≠ 0) (hbad : ¬ Irreducible (pull B G)) :
    ∃ C D : Mat r, C.det ≠ 0 ∧ D.det ≠ 0 ∧ B = C*D ∧
      entryBound (modulus hg) C ∧ ¬ Irreducible (pull C G) := by
  have he : 0 < modulus hg := (Smith.uniform_list_second.{_,0,0} (F := G) hr hg).1
  by_cases hi : Irreducible G
  · obtain ⟨C,D,hC,hD,heq,hc,_,hcount⟩ :=
      (countComparison_second hi hg).bounded_enlargement he hi.ne_zero hB
    refine ⟨C,D,hC,hD,heq,hc,?_⟩
    intro hgood
    apply hbad
    exact irreducible_pull_of_count hB hi.ne_zero
      (hcount.trans ((factorCount_one hgood).trans (factorCount_one hi).symm)).le hi (dvd_refl _)
  exact ⟨1,B,by simp,hB,(one_mul B).symm,entryBound.identity he,by simpa using hi⟩

/-- Bounded-index replacement in the saturated lattice with basis
`V`. The equation `G` may be its entire torsion-free part. -/
theorem bounded_failed_section {F : Laurent K n} {V : Rect n r}
    (hr : 2 ≤ r) (hv : entryBound A V) (h : chartPull V F ≠ 0) (hd : G ∣ chartPull V F)
    (hg : FullRank G) (hB : B.det ≠ 0) (hbad : ¬ Irreducible (pull B G)) :
    ∃ C D : Mat r, C.det ≠ 0 ∧ D.det ≠ 0 ∧ B = C*D ∧
      entryBound (r.factorial * (sectionConstant F * A)^r) C ∧
      ¬ Irreducible (pull C G) := by
  obtain ⟨C,D,hC,hD,heq,hc,hbad'⟩ := bounded_failed_pull hr hg hB hbad
  exact ⟨C,D,hC,hD,heq,hc.weaken (chartPull_modulus_bound hr hv h hd hg),hbad'⟩

end Schinzel
