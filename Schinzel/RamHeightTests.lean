module

public import Schinzel.RamHeightBound
public import Schinzel.PencilWitt

@[expose] public section

/-!
# Numerical tests in the asymmetric estimate

Take Z = log N. A uniform enlargement of M suffices for the area,
degree and height conditions needed by the critical-value inequality.
-/

noncomputable section
namespace Schinzel.Critical.Chart
open Real Witt.ArithmeticPlaces Witt.LineAtlas
variable {ι : Type*} {s : Finset ι} {a a' : ι → ℤ}
  {B C m : ℕ} (D : Chart s a a' B C) {N M R H : ℝ}

def wittConstant (m : ℕ) (s : Finset ι) (d : ι → ℚ) (R : ℝ) : ℝ :=
  max (25*R) (((m:ℝ)+8) * totalConstant s d R + 4*(25*R))

theorem wittConstant_pos (m : ℕ) (s : Finset ι) (d : ι → ℚ) (hL : 1 ≤ R) :
    0 < wittConstant m s d R := lt_of_lt_of_le (by linarith) (le_max_left _ _)

theorem budget_tests (m : ℕ) (d : ι → ℚ) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hL : 1 ≤ R) (hM : M ≤ N) (hN : 2 ≤ log N) (hpos : 0 < N)
    (hst : 1+log (25*R) ≤ log N) (hBC : (B:ℝ)*C ≤ R*M) (hH : H ≤ R*log N) :
    (↑((4*B+1)*(4*C+1):ℕ):ℝ) ≤ wittConstant m s d R * M ∧
    1 + log (↑((4*B+1)*(4*C+1):ℕ):ℝ) ≤ 2*log N ∧
    D.budget m d H ≤ wittConstant m s d R * M * log N := by
  have hl : 0 < R := zero_lt_one.trans_le hL
  have hm : 0 ≤ M :=
    nonneg_of_mul_nonneg_right ((by positivity : (0:ℝ) ≤ B*C).trans hBC) hl
  have he := area_le hB hC hBC
  have h₀ : 0 ≤ log N := by linarith
  have h₁ : 1 + log (↑((4*B+1)*(4*C+1):ℕ):ℝ) ≤ 2*log N := by
    have hh := log_le_log (by positivity) (he.trans (mul_le_mul_of_nonneg_left hM (by positivity)))
    rw [log_mul (by positivity) hpos.ne'] at hh
    linarith
  refine ⟨he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm),h₁,?_⟩
  have ht : D.total d H ≤ totalConstant s d R * M * log N := by
    simpa only [total_rat] using D.total_le (K := ℚ) d hB hC hL hM (by linarith) hpos hBC hH
  have ht' : 2 * log (↑((4*B+1)*(4*C+1):ℕ):ℝ) ≤ 4*log N := by linarith
  have ha := (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ)
    ((4*B+1)*(4*C+1)))).trans (mul_le_mul_of_nonneg_right he (by positivity))
  have hc : (((m:ℝ)+8)*totalConstant s d R + 4*(25*R)) ≤ wittConstant m s d R := le_max_right _ _
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (m:ℝ)+8))
    ha).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hm) h₀)
  exact le_of_eq (by ring)

variable {L α : Type*} [Field L] [NumberField L] [Fintype α]
  {F : α → Type} [∀ r, Field (F r)] [∀ r, NumberField (F r)]
  {t u : ∀ r, F r} {b c p q v : Vec m} {d : ι → ℚ}

theorem excess_uniform (e : ∀ r, F r →+* L)
    (ha : Set.InjOn a s) (hd : ∀ i ∈ s, d i ≠ 0)
    (hinj : Function.Injective (fun r => (e r (t r),e r (u r))))
    (hg : ∀ r, IntermediateField.adjoin ℚ {t r,u r} = ⊤)
    (h : ∀ r, Centre s a a' (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r))
    (hH : 0 ≤ H) (hN : ∀ i ∈ s, ‖(a i : ℂ)‖ ≤ exp H)
    (hp : p = D.u • b + D.v • c) (hq : q = D.w • b + D.z • c)
    (hb : radius b ≤ B) (hc : radius c ≤ C)
    (hpv : line p v = 0) (hqv : line q v = 1)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hL : 1 ≤ R) (hM : M ≤ N)
    (hlog : 2 ≤ log N) (hpos : 0 < N) (hst : 1+log (25*R) ≤ log N)
    (hBC : (B:ℝ)*C ≤ R*M) (hfreq : H ≤ R*log N)
    (P : ∀ r, RangePredicate (F r))
    (hP : ∀ r, RangeTop (P r)) (hW : ∀ r, AffineTheorem (P r)) :
    (∑ r, (height (u r - 1) - numeratorRadical (u r - 1))) ≤
      (40+18*(6*(16+Witt.denominatorConstant))) *
        ((radius v:ℝ)*(wittConstant m s d R * M)/(log N)^5 +
        4*(wittConstant m s d R * M)*(2*log N)^(7*(32^18 : ℕ)+1)) := by
  obtain ⟨h₁,h₂,h₃⟩ := D.budget_tests m d hB hC hL hM hlog hpos hst hBC hfreq
  exact D.excess e ha hd hinj hg h hH hN hp hq hb hc hpv hqv hlog h₁ h₂ h₃ P hP hW

end Schinzel.Critical.Chart
