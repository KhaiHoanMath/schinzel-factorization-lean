module

public import Schinzel.FibreCount

@[expose] public section

/-!
# Total branch loss over finitely many discs

At a point x, the degree drop and the multiplicity of the gcd together
are bounded by the order of the resultant. A zero at y = 0 costs one more,
which can be charged to the order of the constant coefficient in y.
The bounds add over a family of finite sets with bounded overlap.
-/

namespace Schinzel
open Polynomial
open scoped Classical

variable {K ι : Type*} [Field K] {F : Polynomial (K[X])} {R : K[X]}

theorem fibreLoss_le_orders (x : K) (hf : F.map (evalRingHom x) ≠ 0)
    (h₀ : F.coeff 0 ≠ 0)
    (hord : let f := F.map (evalRingHom x)
            F.natDegree - f.natDegree + (gcd f f.derivative).natDegree ≤ R.rootMultiplicity x) :
    fibreLoss F.natDegree (F.map (evalRingHom x)) ≤
      2 * R.rootMultiplicity x + (F.coeff 0).rootMultiplicity x := by
  have hzero : (if (F.map (evalRingHom x)).eval 0 = 0 then 1 else 0) ≤
      (F.coeff 0).rootMultiplicity x := by
    split
    · rename_i hz
      rw [← coeff_zero_eq_eval_zero, coeff_map] at hz
      exact (rootMultiplicity_pos h₀).mpr hz
    · exact Nat.zero_le _
  have h := fibreLoss_le F.natDegree hf
  dsimp only at hord
  omega

/-- The sum of the fibre losses over an arbitrary finite set is controlled
by the sum of degrees, with coefficient two on the resultant. -/
theorem fibreLoss_sum (s : Finset K) (hf : ∀ x ∈ s, F.map (evalRingHom x) ≠ 0)
    (h₀ : F.coeff 0 ≠ 0)
    (hord : ∀ x ∈ s, let f := F.map (evalRingHom x)
            F.natDegree - f.natDegree + (gcd f f.derivative).natDegree ≤ R.rootMultiplicity x) :
    (∑ x ∈ s, fibreLoss F.natDegree (F.map (evalRingHom x))) ≤
      2 * R.natDegree + (F.coeff 0).natDegree := by
  have h := Finset.sum_le_sum fun x hx => fibreLoss_le_orders x (hf x hx) h₀ (hord x hx)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (sum_multiplicities_le R s))
    (sum_multiplicities_le _ _))

/-- A finite set can occur in several discs. We count its contribution
with multiplicity at most the overlap bound. -/
theorem sum_le_of_overlap {α : Type*} (T : Finset ι) (S : ι → Finset α)
    (v : α → ℕ) {B : ℕ} (hov : ∀ x, (T.filter fun i => x ∈ S i).card ≤ B) :
    (∑ i ∈ T, ∑ x ∈ S i, v x) ≤ B * ∑ x ∈ T.biUnion S, v x := by
  have he (i : ι) (hi : i ∈ T) : (∑ x ∈ S i, v x) =
      ∑ x ∈ T.biUnion S, if x ∈ S i then v x else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    exact ⟨fun hx => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hx⟩, hx⟩,
      fun hx => (Finset.mem_filter.mp hx).2⟩
  rw [Finset.sum_congr rfl he, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hov x)

end Schinzel
