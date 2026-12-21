module

public import Schinzel.ArchOrbitSum

@[expose] public section

/-!
# The contribution of the pencil to a critical sum

The height estimates use logarithmic frequency H. The charge itself
may be evaluated at a larger scale K log N.
-/

noncomputable section
namespace Schinzel.Arch
open Real Finset NumberField Module Witt.ArithmeticPlaces
open Critical.Chart

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {q : Chart ι} {d : ι → ℚ}
variable {B C : ℕ} {H K R M N E : ℝ}

def archConstant (s : Finset ι) (d : ι → ℚ) (K R : ℝ) : ℝ :=
  25*R*archCharge s d K + 6*s.card*totalConstant s d R

variable {α L : Type} [Fintype α] [Field L] [NumberField L]
  {F : α → Type} [∀ r, Field (F r)] [∀ r, NumberField (F r)] {t u : ∀ r, F r}

theorem pencil_charge (D : Critical.Chart s n q.m B C)
    (e : ∀ r, F r →+* L) (ha : Set.InjOn n s) (hd : ∀ i ∈ s, d i ≠ 0)
    (hinj : Function.Injective (fun r => (e r (t r),e r (u r))))
    (h : ∀ r, Critical.Centre s n q.m (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r))
    (hH : 0 ≤ H) (hn : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hR : 1 ≤ R) (hM : M ≤ N)
    (hlog : 1 ≤ log N) (hpos : 0 < N) (hBC : (B:ℝ)*C ≤ R*M)
    (hfreq : H ≤ R*log N) (hK : 0 ≤ K)
    (hE : ∑ r, (height (u r - 1) - numeratorRadical (u r - 1)) ≤ E) :
    ∑ r, centreCharge D d (K*log N) (t r) (u r) ≤ archConstant s d K R * M * log N + E := by
  obtain ⟨h₁,h₂⟩ := D.coordinates e ha hd hinj h hH hn
  have hcount := (Nat.cast_le.mpr h₁).trans (area_le hB hC hBC)
  have htotal : D.total d H ≤ totalConstant s d R * M * log N := by
    simpa only [total_rat] using D.total_le (K := ℚ) d hB hC hR hM hlog hpos hBC hfreq
  have h₀ : 0 ≤ 6*(∑ i ∈ s, rationalCost (d i)) :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => rationalCost_nonneg _)
  have h₃ : archCharge s d (K*log N) ≤ archCharge s d K * log N := by
    rw [archCharge,archCharge,add_mul,← mul_assoc]
    exact add_le_add le_rfl (le_mul_of_one_le_right h₀ hlog)
  have h₄ : 0 ≤ archCharge s d K * log N :=
    mul_nonneg (add_nonneg (mul_nonneg (by unfold orbitConstant; positivity) hK) h₀)
      (zero_le_one.trans hlog)
  rw [show (∑ r, centreCharge D d (K*log N) (t r) (u r)) =
      (Fintype.card α:ℝ)*archCharge s d (K*log N) +
        6*s.card*(∑ r, D.mass (t r) (u r)) +
        ∑ r, (height (u r - 1) - numeratorRadical (u r - 1)) by
      rw [mul_sum]
      simp only [centreCharge,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]]
  refine add_le_add ?_ hE
  refine (add_le_add ((mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hcount h₄))
    (mul_le_mul_of_nonneg_left (h₂.trans htotal)
      (by positivity : (0:ℝ) ≤ 6*s.card))).trans_eq ?_
  unfold archConstant
  ring

end Schinzel.Arch
