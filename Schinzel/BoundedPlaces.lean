module

public import Schinzel.IntegralPlaces

@[expose] public section

/-!
# Rational coefficients in extensions of bounded degree

At a finite place, the absolute value of a rational coefficient is at
most its denominator raised to the absolute degree of the field. This
bound is uniform even when both the field and the place vary.
-/

namespace Schinzel
open NumberField

universe u
variable {L : Type u} [Field L] [NumberField L]

/-- Each local factor of an integer is at most one. Their product gives
a lower bound for any one of them. -/
theorem inv_pow_le_finitePlace_natCast (v : FinitePlace L) {m : ℕ} (hm : 0 < m) :
    ((m : ℝ) ^ Module.finrank ℚ L)⁻¹ ≤ v (m : L) := by
  classical
  have hm' : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hs := FinitePlace.hasFiniteMulSupport hm'
  let S := insert v (Set.Finite.toFinset hs)
  have hf := FinitePlace.prod_eq_inv_abs_norm hm'
  have hsub : Function.mulSupport (fun w : FinitePlace L => w (m : L)) ⊆ S := by
    intro w hw
    exact Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hs).mpr hw)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Algebra.norm_natCast, Rat.cast_inv,
    Rat.cast_abs, Rat.cast_pow, Rat.cast_natCast, abs_of_nonneg (by positivity)] at hf
  rw [← hf, ← Finset.mul_prod_erase S _ (Finset.mem_insert_self v _)]
  apply mul_le_of_le_one_right (v.val.nonneg _)
  apply Finset.prod_le_one₀ (fun w _ => w.val.nonneg _)
  intro w _
  exact finitePlace_le_one_iff.mpr ⟨m, map_natCast _ _⟩ w

/-- A local denominator estimate for any rational number. -/
theorem finitePlace_rat_le (v : FinitePlace L) (q : ℚ) :
    v (algebraMap ℚ L q) ≤ (q.den : ℝ) ^ Module.finrank ℚ L := by
  have hn : v (q.num : L) ≤ 1 := finitePlace_le_one_iff.mpr ⟨q.num, map_intCast _ _⟩ v
  have hd : 0 < v (q.den : L) := v.val.pos (Nat.cast_ne_zero.mpr q.den_ne_zero)
  have hp : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  rw [eq_ratCast, Rat.cast_def]
  change v.val _ ≤ _
  rw [map_div₀, div_eq_mul_inv]
  refine (mul_le_of_le_one_left (inv_nonneg.mpr hd.le) hn).trans ?_
  exact (inv_le_comm₀ hd (by positivity)).mpr (inv_pow_le_finitePlace_natCast v q.den_pos)

/-- A finite list of rational coefficients is bounded at every place of
every number field of degree at most D. -/
theorem bounded_places (D : ℕ) (s : Finset ℚ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (L : Type u) [Field L] [NumberField L], Module.finrank ℚ L ≤ D →
      ∀ q ∈ s, (∀ σ : L →+* ℂ, ‖σ (algebraMap ℚ L q)‖ ≤ B) ∧
        ∀ v : FinitePlace L, v (algebraMap ℚ L q) ≤ B := by
  let b := fun q : ℚ => max |(q : ℝ)| ((q.den : ℝ) ^ D)
  obtain ⟨B, hB⟩ := (s.finite_toSet.image b).bddAbove
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro E _ _ hD q hq
  have h : b q ≤ max 1 B := (hB ⟨q, hq, rfl⟩).trans (le_max_right _ _)
  constructor
  · intro σ
    rw [RingHom.map_rat_algebraMap, eq_ratCast, Complex.norm_ratCast]
    exact (le_max_left _ _).trans h
  · intro v
    have hd : 1 ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
    exact (finitePlace_rat_le v q).trans
      ((pow_le_pow_right₀ hd hD).trans ((le_max_right _ _).trans h))

/-- A single denominator works at every finite place in every extension.
This statement does not require a bound on the degree of the extension. -/
theorem bounded_denominators (s : Finset ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ (L : Type u) [Field L] [NumberField L] (v : FinitePlace L),
      ∀ q ∈ s, v (algebraMap ℚ L q) * v (d : L) ≤ 1 := by
  refine ⟨∏ q ∈ s, q.den, Finset.prod_pos fun q _ => q.den_pos, ?_⟩
  intro E _ _ v q hq
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem Rat.den hq
  change v.val _ * v.val _ ≤ _
  rw [← map_mul, eq_ratCast, Rat.cast_def, hk, Nat.cast_mul, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  exact finitePlace_le_one_iff.mpr
    ⟨(q.num : 𝓞 E) * (k : 𝓞 E), by rw [map_mul, map_intCast, map_natCast]⟩ v

end Schinzel
