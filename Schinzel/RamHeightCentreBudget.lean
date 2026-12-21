module

public import Schinzel.RamHeightTests
public import Schinzel.FiniteContactExcess

@[expose] public section

/-!
# Summing the finite-place budget for one omitted relation

The first five terms in a record cost are ordinary heights or residue
discriminants. Only the final term needs the asymmetric estimate.
The two contributions are kept separate until the last step.
-/

noncomputable section
namespace Schinzel.Critical.Chart
open Finset Real FiniteJet FiniteContact Witt.ArithmeticPlaces Witt.LineAtlas

variable {ι K : Type} [Field K] [NumberField K] {s : Finset ι} {a a' : ι → ℤ}
  {B C m : ℕ} (D : Chart s a a' B C) {N M R H : ℝ} {T S : K} {d₀ : ι → K}

/-- Ordinary heights of all the unscaled characters on the support. -/
theorem height_characters (h : Centre s a a' d₀ T S) :
    ∑ z ∈ s, height (T ^ a z * S ^ a' z) ≤ s.card * D.mass T S := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [D.ha i hi,D.hb i hi,← D.monomial h.nonzero_t h.nonzero_s]
  refine (Arch.height_mul _ _).trans ?_
  rw [Arch.height_zpow,Arch.height_zpow]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (D.hp _ hi)) (pointHeight_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (D.hq _ hi)) (pointHeight_nonneg _))

def centreConstant (s : Finset ι) (d : ι → ℚ) (R : ℝ) : ℝ :=
  3 * (1+s.card) * criticalConstant s d R + 25 * R * (2 * log⁺ ‖(s.card.factorial:ℤ)‖)

theorem centre_point (h : Centre s a a' d₀ T S) (j : ℕ) :
    centreBudget s a a' d₀ T S j ≤
      3 * (1+s.card) * (D.mass T S + logRootDiscr K +
        (pointHeight (transverse s a a' d₀ T S) + pointHeight (jet s a (weight a a' d₀ T S) j))) +
      2 * log⁺ ‖(s.card.factorial:ℤ)‖ + 2 * (height (S-1) - numeratorRadical (S-1)) := by
  have hf : height (s.card.factorial:K) = log⁺ ‖(s.card.factorial:ℤ)‖ := by
    rw [← Arch.height_int K _,Int.cast_natCast]
    rfl
  rw [centreBudget,hf]
  refine add_le_add ?_ le_rfl
  let X := pointHeight (transverse s a a' d₀ T S)
  let Y := pointHeight (jet s a (weight a a' d₀ T S) j)
  have hx : 0 ≤ X := pointHeight_nonneg _
  have hy : 0 ≤ Y := pointHeight_nonneg _
  have hd : 0 ≤ logRootDiscr K := logRootDiscr_nonneg
  have he : 0 ≤ (s.card:ℝ) * (logRootDiscr K + X + Y) := by positivity
  change 3 * _ + 3 * X + 3 * Y + _ + logRootDiscr K ≤ _
  linarith only [he,hd,D.height_characters h,D.mass_nonneg T S]

variable {L α : Type*} [Field L] [NumberField L] [Fintype α]
  {F : α → Type} [∀ r, Field (F r)] [∀ r, NumberField (F r)]
  {t u : ∀ r, F r} {b c p q v : Vec m} {d : ι → ℚ}

include D

private theorem budget_of_excess (e : ∀ r, F r →+* L)
    (ha : Set.InjOn a s) (hd : ∀ i ∈ s, d i ≠ 0)
    (hinj : Function.Injective (fun r => (e r (t r),e r (u r))))
    (hg : ∀ r, IntermediateField.adjoin ℚ {t r,u r} = ⊤)
    (h : ∀ r, Centre s a a' (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r))
    (hH : 0 ≤ H) (hN : ∀ i ∈ s, ‖(a i : ℂ)‖ ≤ exp H)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hL : 1 ≤ R) (hM : M ≤ N)
    (hlog : 2 ≤ log N) (hpos : 0 < N)
    (hBC : (B:ℝ)*C ≤ R*M) (hfreq : H ≤ R*log N)
    (hm : ∀ i ∈ s, ‖(a' i : ℂ)‖ ≤ exp H) {j : α → ℕ} (hj : ∀ r, j r ≤ s.card)
    {E : ℝ} (hE : (∑ r, (height (u r - 1) - numeratorRadical (u r - 1))) ≤ E) :
    (∑ r, centreBudget s a a' (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r) (j r)) ≤
      centreConstant s d R * M * log N + 2 * E := by
  obtain ⟨hα,hct⟩ := D.critical_height e ha hd hinj hg h hH hN hm hj hB hC hL hM
    (by linarith) hpos hBC hfreq
  refine (sum_le_sum fun r _ => D.centre_point (h r) (j r)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul,card_univ,← mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hE (by norm_num))
  have hα' := hα.trans (le_mul_of_one_le_right
    (le_trans (Nat.cast_nonneg _) hα) (show 1 ≤ log N by linarith))
  have hf : 0 ≤ 2 * log⁺ ‖(s.card.factorial:ℤ)‖ :=
    mul_nonneg (by norm_num) posLog_nonneg
  refine (add_le_add (mul_le_mul_of_nonneg_left hct
    (by positivity : 0 ≤ 3 * (1+(s.card:ℝ)))) (mul_le_mul_of_nonneg_right hα' hf)).trans_eq ?_
  unfold centreConstant
  ring

theorem centre_budget (e : ∀ r, F r →+* L)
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
    (hm : ∀ i ∈ s, ‖(a' i : ℂ)‖ ≤ exp H) {j : α → ℕ} (hj : ∀ r, j r ≤ s.card)
    (P : ∀ r, RangePredicate (F r))
    (hP : ∀ r, RangeTop (P r)) (hW : ∀ r, AffineTheorem (P r)) :
    (∑ r, centreBudget s a a' (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r) (j r)) ≤
      centreConstant s d R * M * log N + 2 * ((40+18*(6*(16+Witt.denominatorConstant))) *
        ((radius v:ℝ)*(wittConstant m s d R * M)/(log N)^5 +
        4*(wittConstant m s d R * M)*(2*log N)^(7*(32^18 : ℕ)+1))) := by
  exact D.budget_of_excess e ha hd hinj hg h hH hN hB hC hL hM hlog hpos hBC hfreq hm hj
    (D.excess_uniform e ha hd hinj hg h hH hN hp hq hb hc hpv hqv hB hC hL hM
      hlog hpos hst hBC hfreq P hP hW)

end Schinzel.Critical.Chart
