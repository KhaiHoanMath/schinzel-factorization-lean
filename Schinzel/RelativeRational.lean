module

public import Schinzel.RelativeIntegral
public import Schinzel.RelativeIntegralBasis
public import Schinzel.RelativeAssociated
public import Schinzel.RelativeGauss
public import Schinzel.RelativePrimitive

@[expose] public section

/-!
# The rational-base discriminant comparison

The leading coefficient need not be a unit. Truncations give a family
of algebraic integers with discriminant exactly that of the equation.
-/

namespace Schinzel
open Polynomial NumberField Real

variable {E : Type*} [Field E] [NumberField E] {P : ℤ[X]} {H : ℚ[X]}

theorem rational_row_index (pb : PowerBasis ℚ E) (hx : pb.gen ≠ 0)
    (hi : Irreducible (P.map (Int.castRingHom ℚ)))
    (hr : aeval pb.gen (P.map (Int.castRingHom ℚ)) = 0) :
    ∃ m : ℤ, (P.map (Int.castRingHom ℚ)).discr = (m:ℚ)^2 * (NumberField.discr E : ℚ) := by
  let f := P.map (Int.castRingHom ℚ)
  have hc (i : ℕ) : IsIntegral ℤ (algebraMap ℚ E (f.coeff i)) := by
    simp only [f, coeff_map, Int.coe_castRingHom, map_intCast]
    exact isIntegral_intCast _
  rw [← relativeRow_discr_eq pb hi hr]
  exact discr_integral_family _ ((Fintype.card_fin _).trans pb.finrank.symm)
    (fun i => relativeRow_integral hx hr hc _)

theorem rational_field_discriminant_le (pb : PowerBasis ℚ E) (hx : pb.gen ≠ 0)
    (hi : Irreducible H) (hr : aeval pb.gen H = 0) :
    log |(NumberField.discr E : ℝ)| ≤ discriminantHeight H := by
  obtain ⟨P, hp, ha⟩ := rational_primitive_rep hi.ne_zero
  have hi' := ha.irreducible hi
  have hn := irreducible_discr_ne_zero hi'
  have hr' : aeval pb.gen (P.map (Int.castRingHom ℚ)) = 0 := by
    obtain ⟨g, hg⟩ := ha.dvd
    rw [hg, map_mul, hr, zero_mul]
  obtain ⟨m, hm⟩ := rational_row_index pb hx hi' hr'
  have hne : m ≠ 0 := by rintro rfl; simp [hm] at hn
  rw [discriminantHeight_associated ha hi.natDegree_pos,
    rational_discriminant_height hn (primitive_gauss hp)]
  refine log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero E))) ?_
  rw [hm, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_intCast, abs_mul, abs_pow]
  have hu : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hne
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hu)

end Schinzel
