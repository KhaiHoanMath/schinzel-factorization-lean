module

public import Schinzel.BoundedHouse
public import Schinzel.BoundedPlaces
public import Schinzel.RootGap

@[expose] public section

/-!
# Roots of bounded degree on collision-free lines

The ratios of the original coefficients give both a common denominator
and an archimedean bound for the roots of every collision-free
specialization. After clearing the denominator, finiteness follows from
the bounds on the degree and the house.
-/

namespace Schinzel
open NumberField

universe u v
variable {n : ℕ}

/-- All roots of bounded degree of all collision-free specializations
belong to a fixed finite set, after any embedding in E. -/
theorem sparse_roots_finite (E : Type v) [Field E] [CharZero E] [IsAlgClosed E]
    (R : Laurent ℚ n) (hR : R ≠ 0) (D : ℕ) :
    ∃ s : Finset E, ∀ a : Vec n, Generic (collisionSet R) a →
      ∀ (L : Type u) [Field L] [NumberField L], Module.finrank ℚ L ≤ D →
      ∀ z : Lˣ, LaurentPolynomial.eval₂ (algebraMap ℚ L) z (spec a R) = 0 →
      ∀ σ : L →+* E, σ z.val ∈ s := by
  classical
  let T := R.coeff.support
  let S := T.biUnion fun i => T.image fun j => R.coeff i / R.coeff j
  have hS (i : Vec n) (hi : i ∈ T) (j : Vec n) (hj : j ∈ T) :
      R.coeff i / R.coeff j ∈ S :=
    Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
  obtain ⟨d, hd, hdS⟩ := bounded_denominators.{u} S
  obtain ⟨B, hB, hBS⟩ := bounded_places.{u} D S
  obtain ⟨U, hU⟩ := bounded_house_finite.{u,v} E D ((d : ℝ) * (T.card * B))
  refine ⟨U.image (fun x => x / (d : E)), ?_⟩
  intro a ha L _ _ hL z hz σ
  have hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ (line a i - line a j).natAbs := by
    intro i hi j hj h
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr fun e => h (support_separated R ha hi hj e))
  have hi : IsIntegral ℤ ((d : L) * (z : L)) := by
    have hv (w : FinitePlace L) : w ((d : L) * (z : L)) ≤ 1 := by
      have hwp : 0 < w (d : L) := w.val.pos (Nat.cast_ne_zero.mpr hd.ne')
      have hw : w (d : L) ≤ 1 := finitePlace_le_one_iff.mpr ⟨d, map_natCast _ _⟩ w
      have h1 : 1 ≤ 1 / w (d : L) := by rw [one_div]; exact (one_le_inv₀ hwp).mpr hw
      have hr (i : Vec n) (hi : i ∈ T) (j : Vec n) (hj : j ∈ T) :
          w (algebraMap ℚ L (R.coeff i / R.coeff j)) ≤ 1 / w (d : L) :=
        (le_div_iff₀ hwp).mpr (hdS L w _ (hS i hi j hj))
      have hm := root_gap_bound_nonarchimedean (ν := w.val) hR hsep hz h1 hr w.add_le
      rw [pow_one] at hm
      rw [map_mul, mul_comm]
      exact (le_div_iff₀ hwp).mp hm
    obtain ⟨x, hx⟩ := finitePlace_le_one_iff.mp hv
    rw [← hx]
    exact x.2
  have hhouse (τ : L →+* ℂ) :
      ‖τ ((d : L) * (z : L))‖ ≤ (d : ℝ) * (T.card * B) := by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h := root_gap_bound (ν := (InfinitePlace.mk τ).val) hR hsep hz hB
      (fun i hi j hj => (hBS L hL _ (hS i hi j hj)).1 τ)
    rw [pow_one] at h
    exact h
  refine Finset.mem_image.mpr ⟨_, hU L hL _ hi hhouse σ, ?_⟩
  rw [map_mul, map_natCast, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

end Schinzel
