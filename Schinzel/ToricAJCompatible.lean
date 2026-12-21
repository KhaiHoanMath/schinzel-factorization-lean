module

public import Schinzel.ToricAJAxes
public import Schinzel.ToricAJDerivExt

@[expose] public section

/-!
# Compatibility of the two extensions of a partial derivative

Differentiate with respect to the outer variable in the first
presentation of the germ. In the second presentation the same
operation differentiates each coefficient in the inner ring.
-/

namespace Schinzel.Toric.Axes

variable {L : Type*} [Field L]

private lemma derivative_map (f : Iter L) :
    PowerSeries.derivative (PowerSeries.map (ι L) f) =
      PowerSeries.map (ι L) (PowerSeries.derivative f) := by
  ext j
  rw [PowerSeries.coeff_derivative,PowerSeries.coeff_map,PowerSeries.coeff_map,
    PowerSeries.coeff_derivative,map_mul,map_add,map_natCast,map_one]

private lemma swap_coeff (x : Germ L) (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (second L x)) =
      PowerSeries.coeff j (PowerSeries.coeff i (first L x)) :=
  (second_coeff _ _ _).trans (first_coeff _ _ _).symm

private lemma swap_derivative (x : Germ L) (j : ℕ) :
    PowerSeries.derivative (PowerSeries.coeff j (second L x)) =
      PowerSeries.coeff j (second L ((first L).symm (PowerSeries.derivative (first L x)))) := by
  ext i
  rw [PowerSeries.coeff_derivative,swap_coeff,swap_coeff,(first L).apply_symm_apply,
    PowerSeries.coeff_derivative]
  rw [mul_add,mul_one,mul_add,mul_one,mul_comm _ (i:L),
    mul_comm _ (i:PowerSeries L),← nsmul_eq_mul,← nsmul_eq_mul,map_add,map_nsmul]

theorem compatible (L : Type*) [Field L] :
    ∃ (D : Germ L → Germ L) (ε : Local L → Local L),
      (∀ x, PowerSeries.derivative (along (first L) x) = along (first L) (D x)) ∧
      (∀ x y, ε (x+y) = ε x+ε y) ∧
      (∀ x y, ε (x*y) = ε x*y+x*ε y) ∧
      (∀ x, ε (along (second L) x) = along (second L) (D x)) := by
  obtain ⟨ε,ha,hm,hc⟩ := exists_inner_derivation L
  let D (x : Germ L) := (first L).symm (PowerSeries.derivative (first L x))
  refine ⟨D,ε,fun x => ?_,ha,hm,fun x => ?_⟩
  · change PowerSeries.derivative (PowerSeries.map (ι L) (first L x)) =
      PowerSeries.map (ι L) (first L (D x))
    unfold D
    rw [derivative_map,(first L).apply_symm_apply]
  · change ε (PowerSeries.map (algebraMap _ _) (second L x)) =
      PowerSeries.map (ι L) (second L (D x))
    ext i
    rw [hc,PowerSeries.coeff_map,swap_derivative]
    rfl

end Schinzel.Toric.Axes
