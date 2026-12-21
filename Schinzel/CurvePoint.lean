module

public import Schinzel.RelationBinomial
public import Schinzel.CurveCut
public import Schinzel.PrimitiveImage
public import Schinzel.Specialization

@[expose] public section

/-!
# A degree bound for points on a curve

Suppose the image of a box of radius B on an irreducible variety
has dimension at most C(B+1). On a primitive power line a nontorsion
point generates the field of the parameter. The shortest relation
gives a binomial through the point. Cutting by it bounds the field
degree by C times the length of that relation, unless the binomial
already vanishes on the variety. In the latter case a single fixed
relation suffices for all nontorsion points of the variety.
-/

namespace Schinzel
open AddMonoidAlgebra
open scoped Polynomial
variable {K : Type*} [Field K] {n C : ℕ}

theorem outside_curve_degree (P : Ideal (Laurent K n)) [P.IsPrime]
    (hb : ∀ B : ℕ, imageDim (Ideal.Quotient.mkₐ K P) B ≤ C * (B+1)) :
    Outside (fun a : Vec n => coordGcd a = 1 →
      ∀ (p : K[X]) [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0), RankOne.NonTorsion p →
      P ≤ RingHom.ker (lineEvalPoly a p hp) →
      ∀ (D : ℕ) (v : Vec n), v ≠ 0 → inBox D v → line a v = 0 → p.natDegree ≤ C * D) := by
  classical
  by_cases h : ∃ w : Vec n, w ≠ 0 ∧ single w (1 : K) - 1 ∈ P
  · obtain ⟨w, hw, hw'⟩ := h
    refine ⟨{w}, ?_⟩
    intro a ha _ p _ hp ht hle
    exact (ha w (Finset.mem_singleton_self _) hw
      ((lineEval_binomial hp ht a w).mp (hle hw'))).elim
  refine ⟨∅, ?_⟩
  intro a _ ha p _ hp ht hle D v hv hb' he
  obtain ⟨B, hB⟩ := primitive_image ha hp
  have hne : single v (1 : K) - 1 ∉ P := fun h' => h ⟨v, hv, h'⟩
  have hw : single v (1 : K) - 1 ∈ window K n D := by
    apply Submodule.sub_mem _ (single_mem_window hb' 1)
    exact single_mem_window (v := (0 : Vec n)) (by intro i; simp) (1 : K)
  exact hB.trans (curve_cut_sharp P _ hle hb hne ((lineEval_binomial hp ht a v).mpr he) hw B)

end Schinzel
