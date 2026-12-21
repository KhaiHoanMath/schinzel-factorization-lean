module

public import Schinzel.ToricClosedContacts

@[expose] public section

/-!
# The linear conditions for high order vanishing on the graph

Each of the d − 1 local remainder coefficients contributes R rows.
In each row it suffices to retain the scalar coefficients through
degree M + c + aR along the graph. The statement only imposes
the bound on the input polynomials when interpreting the kernel.
-/

namespace Schinzel.Toric
open Polynomial Finset

variable {K : Type*} [Field K] {d M c a R : ℕ}
  {u : Fin d → Fin (d-1) → Polynomial (K[X])}

private theorem graph_degree (hu : ∀ i j r, ((u i j).coeff r).natDegree ≤ c + a*R)
    {G : Fin d → Polynomial (K[X])} (hg : ∀ i j, ((G i).coeff j).natDegree ≤ M)
    (j : Fin (d-1)) (k : ℕ) :
    ((∑ i, G i * u i j).coeff k).natDegree ≤ M+c+a*R := by
  rw [finsetSum_coeff,add_assoc]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun z _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hg i z.1) (hu i j z.2))

theorem graph_map (hu : ∀ i j r, ((u i j).coeff r).natDegree ≤ c + a*R) :
    ∃ φ : (Fin d → Polynomial (K[X])) →ₗ[K] (Fin ((d-1)*R*(M+c+a*R+1)) → K),
      ∀ G, (∀ i j, ((G i).coeff j).natDegree ≤ M) → φ G = 0 →
        ∀ j, X^R ∣ ∑ i, G i * u i j := by
  let I := (Fin (d-1) × Fin R) × Fin (M+c+a*R+1)
  have hc : Fintype.card I = (d-1)*R*(M+c+a*R+1) := by simp [I]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let φ : (Fin d → Polynomial (K[X])) →ₗ[K] (Fin ((d-1)*R*(M+c+a*R+1)) → K) := {
    toFun := fun G n => ((∑ i, G i * u i (e n).1.1).coeff (e n).1.2).coeff (e n).2
    map_add' := by
      intro x y
      funext n
      simp only [Pi.add_apply,add_mul,sum_add_distrib,coeff_add]
    map_smul' := by
      intro r x
      funext n
      simp only [Pi.smul_apply,RingHom.id_apply,smul_mul_assoc,← smul_sum,AddMonoidAlgebra.coeff_smul_apply] }
  refine ⟨φ,?_⟩
  intro G hg he j
  refine X_pow_dvd_iff.mpr fun k hk => AddMonoidAlgebra.ext (Finsupp.ext fun l => ?_)
  rw [coeff_zero]
  by_cases hl : l < M+c+a*R+1
  · let z : I := ((j,⟨k,hk⟩),⟨l,hl⟩)
    have hz := congrFun he (e.symm z)
    change ((∑ i, G i * u i (e (e.symm z)).1.1).coeff
      (e (e.symm z)).1.2).coeff (e (e.symm z)).2 = 0 at hz
    rw [e.apply_symm_apply] at hz
    exact hz
  · exact coeff_eq_zero_of_natDegree_lt ((graph_degree hu hg j k).trans_lt (by omega))

end Schinzel.Toric
