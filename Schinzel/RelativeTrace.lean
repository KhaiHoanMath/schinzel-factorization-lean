module

public import Schinzel.RelativeTruncation
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# The trace discriminant and the polynomial discriminant

The polynomial discriminant in the resultant convention agrees
with the trace discriminant of the truncation family. We first
compare the two conventions for a monic minimal equation.
-/

namespace Schinzel
open Polynomial Finset

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
  [Algebra.IsSeparable K E]

private theorem relative_resultant (pb : PowerBasis K E) :
    let p := minpoly K pb.gen
    resultant p p.derivative p.natDegree (p.natDegree - 1) =
      Algebra.norm K (aeval pb.gen p.derivative) := by
  classical
  intro p
  let L := AlgebraicClosure E
  let φ := algebraMap K L
  have hinj : Function.Injective (fun σ : E →ₐ[K] L => σ pb.gen) :=
    fun _ _ h => pb.algHom_ext h
  have hm : p.Monic := minpoly.monic pb.isIntegral_gen
  have hd : p.natDegree = pb.dim := pb.natDegree_minpoly
  have hfac : p.map φ = ∏ σ : E →ₐ[K] L, (X - C (σ pb.gen)) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (hm.map φ)
      (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hinj) ?_) ?_
    · intro σ
      rw [dvd_iff_isRoot, IsRoot.def, show φ = algebraMap K L from rfl, eval_map_algebraMap,
        aeval_algHom_apply]
      exact (congrArg σ (minpoly.aeval K pb.gen)).trans (map_zero _)
    · rw [natDegree_map_eq_of_injective φ.injective, root_product_degree, AlgHom.card,
        pb.finrank, hd]
  have hg : (p.derivative.map φ).natDegree ≤ p.natDegree - 1 := by
    rw [natDegree_map_eq_of_injective φ.injective]
    exact natDegree_derivative_le p
  have hr := resultant_prod_left univ (fun σ : E →ₐ[K] L => X - C (σ pb.gen))
    (p.derivative.map φ) (p.natDegree-1) (by simp) hg
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hg] at hr
  apply φ.injective
  rw [← resultant_map_map]
  have he : (p.map φ).natDegree = p.natDegree := natDegree_map_eq_of_injective φ.injective p
  rw [← hfac, he] at hr
  rw [hr, show φ = algebraMap K L from rfl, Algebra.norm_eq_prod_embeddings]
  exact prod_congr rfl fun σ _ => by rw [eval_map_algebraMap, aeval_algHom_apply]

theorem relative_discr_powerBasis (pb : PowerBasis K E) :
    Algebra.discr K pb.basis = (minpoly K pb.gen).discr := by
  let p := minpoly K pb.gen
  have hm : p.Monic := minpoly.monic pb.isIntegral_gen
  have hd : p.natDegree = Module.finrank K E := pb.natDegree_minpoly.trans pb.finrank.symm
  have hp : 0 < p.natDegree := hd.symm ▸ Module.finrank_pos
  have h := resultant_deriv (natDegree_pos_iff_degree_pos.mp hp)
  rw [hm.leadingCoeff, mul_one, relative_resultant pb] at h
  rw [Algebra.discr_powerBasis_eq_norm, h, hd, ← mul_assoc, ← mul_pow]
  simp [p]

theorem relativeRow_discr_eq {H : K[X]} (pb : PowerBasis K E)
    (hi : Irreducible H) (hr : aeval pb.gen H = 0) :
    Algebra.discr K (fun i : Fin pb.dim => aeval pb.gen (relativeRow H i.val)) = H.discr := by
  let p := minpoly K pb.gen
  have hp : 0 < p.natDegree := minpoly.natDegree_pos pb.isIntegral_gen
  have hc : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hi.ne_zero
  have ha : Associated p H :=
    (minpoly.irreducible pb.isIntegral_gen).associated_of_dvd hi (minpoly.dvd K pb.gen hr)
  have hd : H.natDegree = p.natDegree := by
    exact le_antisymm (natDegree_le_of_dvd ha.symm.dvd (ne_zero_of_natDegree_gt hp))
      (natDegree_le_of_dvd ha.dvd hi.ne_zero)
  have he : H = C H.leadingCoeff * p := by
    rw [mul_comm]
    exact eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic pb.isIntegral_gen) ha.dvd hd.le
  rw [relativeRow_discr H pb (hd.trans pb.natDegree_minpoly), relative_discr_powerBasis]
  conv_rhs => rw [he, discr_C_mul _ hp _ hc]
  rw [show p.natDegree = pb.dim from pb.natDegree_minpoly]

end Schinzel
