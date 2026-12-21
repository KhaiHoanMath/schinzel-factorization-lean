module

public import Schinzel.Chordal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-!
# Products of chordal distances

The ordered product is independent of the indexing. Each unordered
pair occurs twice, and the mixed pairs between the two affine charts
at a nonarchimedean place contribute one.
-/

namespace Schinzel
variable {K : Type*} [Field K] {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] (v : AbsoluteValue K ℝ)

noncomputable def chordalProduct (z : ι → K) : ℝ :=
  ∏ i, ∏ j, if i = j then 1 else chordal v (z i) (z j)

theorem chordalProduct_comp (z : ι → K) (e : ι' ≃ ι) :
    chordalProduct v (z ∘ e) = chordalProduct v z := by
  unfold chordalProduct
  refine Fintype.prod_equiv e _ _ fun i => ?_
  refine Fintype.prod_equiv e _ _ fun j => ?_
  simp only [Function.comp_apply, e.injective.eq_iff]

theorem chordalProduct_eq_sq {m : ℕ} (z : Fin m → K) :
    chordalProduct v z = (∏ i, ∏ j ∈ Finset.Ioi i, chordal v (z i) (z j)) ^ 2 := by
  calc
    _ = ∏ i, ∏ j ∈ ({i} : Finset (Fin m))ᶜ, chordal v (z i) (z j) := by
      unfold chordalProduct
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Fintype.prod_ite_mem (({i} : Finset (Fin m))ᶜ)]
      simp only [Finset.mem_compl, Finset.mem_singleton, ite_not, eq_comm]
    _ = ∏ i, ∏ j ∈ Finset.Ioi i, chordal v (z i) (z j) * chordal v (z j) (z i) :=
      (Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag
        (fun i j => chordal v (z j) (z i))).symm
    _ = _ := by
      simp only [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      rw [sq, chordal_comm v (z j) (z i)]

theorem chordalProduct_split (hv : IsNonarchimedean v) {m n : ℕ}
    (x : Fin m → K) (y : Fin n → K) (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, 1 < v (y i)) :
    chordalProduct v (Sum.elim x y) =
      (∏ i, ∏ j ∈ Finset.Ioi i, chordal v (x i) (x j)) ^ 2 *
      (∏ i, ∏ j ∈ Finset.Ioi i, chordal v (y i) (y j)) ^ 2 := by
  have hxy (i j) : chordal v (x i) (y j) = 1 := chordal_cross v hv (hx i) (hy j)
  have hyx (j i) : chordal v (y j) (x i) = 1 := (chordal_comm v _ _).trans (hxy i j)
  rw [← chordalProduct_eq_sq, ← chordalProduct_eq_sq]
  simp [chordalProduct, Fintype.prod_sum_type, hxy, hyx]

end Schinzel
