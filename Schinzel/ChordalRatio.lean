module

public import Schinzel.ChordalProduct

@[expose] public section

/-!
# The denominator of the chordal product

Each index occurs once in each position of a pair with every other
index. Its contribution to the denominator therefore has exponent
twice the number of remaining indices.
-/

namespace Schinzel

theorem chordalProduct_ratio {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (v : AbsoluteValue K ℝ) (z : ι → K) :
    chordalProduct v z = v (∏ i, ∏ j, if i = j then (1 : K) else z j - z i) /
      (∏ i, max 1 (v (z i))) ^ (2 * (Fintype.card ι - 1)) := by
  let w (i j : ι) := if i = j then (1 : ℝ) else max 1 (v (z i))
  have hrow (i : ι) : (∏ j, w i j) = max 1 (v (z i)) ^ (Fintype.card ι - 1) := by
    rw [← Finset.prod_erase Finset.univ (f := w i) (a := i) (by simp [w])]
    calc
      _ = ∏ _ ∈ Finset.univ.erase i, max 1 (v (z i)) :=
        Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1.symm
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ]
  have hden : (∏ i, ∏ j, w i j * w j i) =
      (∏ i, max 1 (v (z i))) ^ (2 * (Fintype.card ι - 1)) := by
    simp only [Finset.prod_mul_distrib]
    rw [Finset.prod_comm (f := fun i j => w j i), pow_mul', sq]
    simp only [hrow, Finset.prod_pow]
  rw [← hden]
  simp only [chordalProduct, map_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h, w]
  · simp [h, Ne.symm h, w, chordal]

end Schinzel
