module

public import Schinzel.ToricMonicLine

@[expose] public section

/-!
# An ordinary polynomial for the fibre

Shift the Newton polytope by an exponent a minimizing the weight d.
For a shifted exponent u, keep its Laurent monomial in the base and
give it degree u·d in the fibre. Two terms of equal weight can never
cancel here because their base exponents are distinct.
-/

noncomputable section
namespace Schinzel.Toric

open Polynomial Matrix AddMonoidAlgebra

variable {K : Type*} [Field K] {s D : ℕ} {d a : Vec s} {F : Laurent K s}

def fibrePolynomial (F : Laurent K s) (d a : Vec s) : Polynomial (Laurent K s) :=
  ∑ v ∈ F.coeff.support,
    Polynomial.monomial (line d (v-a)).natAbs (single (v-a) (F.coeff v))

theorem fibreCoefficient_ne_zero (a d : Vec s) {v : Vec s} (hv : v ∈ F.coeff.support) :
    (fibrePolynomial F d a).coeff (line d (v-a)).natAbs ≠ 0 := by
  intro e
  have h := congrArg (fun x : Laurent K s => x.coeff (v-a)) e
  rw [fibrePolynomial,Polynomial.finsetSum_coeff,AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem v hv] at h
  · rw [Polynomial.coeff_monomial,Finsupp.single_eq_same,
      AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same] at h
    exact Finsupp.mem_support_iff.mp hv h
  · intro w _ hne
    rw [Polynomial.coeff_monomial,Finsupp.single_apply]
    split
    · rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne (by simpa using hne.symm)]
    · rfl

theorem fibrePolynomial_window (ha : a ∈ F.coeff.support)
    (hw : WidthBound D F) (i : ℕ) : (fibrePolynomial F d a).coeff i ∈ window K s D := by
  rw [fibrePolynomial,Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun v hv => ?_
  rw [Polynomial.coeff_monomial,Finsupp.single_apply]
  split
  · exact single_mem_window (fun j => (inBox_radius _ j).trans (hw _ hv _ ha)) _
  · exact Submodule.zero_mem _

theorem fibrePolynomial_bound (ha : a ∈ F.coeff.support) (hw : WidthBound D F)
    (hd : radius d ≤ D) : (fibrePolynomial F d a).natDegree ≤ s*(D*D) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [fibrePolynomial,Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun v hv => ?_
  have h : (line d (v-a)).natAbs ≤ s*(D*D) :=
    dotProduct_bound (fun j => (inBox_radius _ j).trans (hw _ hv _ ha))
      (fun j => (inBox_radius _ j).trans hd)
  rw [Polynomial.coeff_monomial,Finsupp.single_eq_of_ne (h.trans_lt hi).ne']

theorem exists_fibre_origin (hf : FullRank F) (hd : d ≠ 0) :
    ∃ a ∈ F.coeff.support, (∀ v ∈ F.coeff.support, 0 ≤ line d (v-a)) ∧
      (fibrePolynomial F d a).coeff 0 ≠ 0 ∧ 0 < (fibrePolynomial F d a).natDegree := by
  have hne : line d ≠ 0 := by
    intro e
    apply hd
    funext i
    have hh := DFunLike.congr_fun e (Pi.single i 1)
    simpa [line,single_dotProduct] using hh
  obtain ⟨u,hu,w,hw,hn⟩ := hf _ hne
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image _ (line d) ⟨u,hu⟩
  refine ⟨a,ha,fun v hv => ?_,?_,?_⟩
  · rw [map_sub]
    exact sub_nonneg.mpr (hmin _ hv)
  · simpa using fibreCoefficient_ne_zero a d ha
  · have ht : ∃ v ∈ F.coeff.support, line d v ≠ line d a := by
      by_cases h : line d u = line d a
      · exact ⟨w,hw,fun e => hn (h.trans e.symm)⟩
      · exact ⟨u,hu,h⟩
    obtain ⟨v,hv,hv'⟩ := ht
    apply lt_of_lt_of_le _ (le_natDegree_of_ne_zero (fibreCoefficient_ne_zero a d hv))
    rw [map_sub]
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hv')

end Schinzel.Toric
