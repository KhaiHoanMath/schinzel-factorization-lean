module

public import Schinzel.ArchJetHeight
public import Schinzel.ArchCatalogue

@[expose] public section

/-!
# Reducing the orbit cost to a sum of heights and contacts
-/

namespace Schinzel.Arch
open Real Finset NumberField Module

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {K : Type*} [Field K] [NumberField K] {H : ℝ} {V : Finset (Mark ι)}

noncomputable def orbitConstant (t : ℕ) : ℝ := 10*((t:ℝ)+1)^3

theorem Orbit.heightCost_le (o : Orbit K s n c) (hH : 1 ≤ H)
    (hn : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H) (hm : ∀ i ∈ s, ‖(o.m i:ℂ)‖ ≤ exp H)
    (hj : o.j ≤ s.card) :
    o.heightCost H ≤ orbitConstant s.card * H +
      6*(∑ i ∈ s, pointHeight (o.v i)) + contact o.S := by
  have hh := zero_le_one.trans hH
  have hp : (0:ℝ) ≤ s.card := Nat.cast_nonneg _
  have h₁ : log (1+s.card) ≤ s.card := by
    linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 1+s.card by positivity)]
  have h₂ : log s.card ≤ s.card := by
    rcases eq_or_lt_of_le hp with he | he
    · rw [← he,log_zero]
    · linarith only [log_le_sub_one_of_pos he]
  have h₃ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold heightCost orbitConstant
  linarith only [o.derivative_height hh hm,o.jet_height hh hn hj,h₁,h₂,h₃,hH,hp,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (s.card:ℝ)),
    mul_le_mul_of_nonneg_left hH hp,
    mul_le_mul_of_nonneg_left hH (show 0 ≤ (s.card:ℝ)^3 by positivity),
    show 0 ≤ (s.card:ℝ)^2*H by positivity, show 0 ≤ (s.card:ℝ)^3 by positivity]
namespace Catalogue

noncomputable def degrees (U : Catalogue s n c V) : ℝ :=
  ∑ i ∈ U.support, (finrank ℚ (U.K i):ℝ)

noncomputable def heights (U : Catalogue s n c V) : ℝ :=
  ∑ i ∈ U.support, (finrank ℚ (U.K i):ℝ) * ∑ j ∈ s, pointHeight ((U.orbit i).v j)

noncomputable def contacts (U : Catalogue s n c V) : ℝ :=
  ∑ i ∈ U.support, (finrank ℚ (U.K i):ℝ) * contact (U.orbit i).S

theorem total_le (U : Catalogue s n c V) (hH : 1 ≤ H)
    (hn : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H)
    (hm : ∀ i ∈ U.support, ∀ j ∈ s, ‖((U.orbit i).m j:ℂ)‖ ≤ exp H)
    (hj : ∀ i ∈ U.support, (U.orbit i).j ≤ s.card) :
    U.total H ≤ orbitConstant s.card * H * U.degrees + 6*U.heights + U.contacts := by
  rw [degrees,heights,contacts,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  apply le_trans (mul_le_mul_of_nonneg_left
    ((U.orbit i).heightCost_le hH hn (hm i hi) (hj i hi)) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

end Catalogue
end Schinzel.Arch
