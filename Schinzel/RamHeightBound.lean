module

public import Schinzel.RamHeightLeading
public import Schinzel.PencilResidues

@[expose] public section

/-!
# The aggregate critical-point bound

The mass, the logarithmic root discriminant, the transverse derivative
and the leading coefficient are all charged simultaneously. The field
of definition may vary with the point, and separate conjugates are
counted separately.
-/

noncomputable section
namespace Schinzel.Critical.Chart
open Arch Finset Real Witt.ArithmeticPlaces FiniteJet FiniteContact

variable {K ι α : Type*} [Field K] [NumberField K] {s : Finset ι} {a b : ι → ℤ}
  {B C : ℕ} (D : Critical.Chart s a b B C) {N M L H : ℝ} {d : ι → ℚ}

def leadingConstant (s : Finset ι) (d : ι → ℚ) (L : ℝ) : ℝ :=
  2 * (log (1+s.card) + ∑ i ∈ s, rationalCost (d i)) +
    s.card * (L + s.card * (L + log (1+s.card)))

theorem leadingConstant_nonneg (s : Finset ι) (d : ι → ℚ) (hL : 1 ≤ L) :
    0 ≤ leadingConstant s d L := by
  have ht : 0 ≤ log (1+s.card) := log_nonneg (by simp)
  have hw : 0 ≤ ∑ i ∈ s, rationalCost (d i) := sum_nonneg fun i _ => rationalCost_nonneg _
  unfold leadingConstant
  positivity

theorem leadingCost_le (s : Finset ι) (d : ι → ℚ) (hN : 1 ≤ log N) (hH : H ≤ L*log N) :
    leadingCost s (fun i => algebraMap ℚ K (d i)) H ≤ leadingConstant s d L * log N := by
  have ht : 0 ≤ log (1+s.card) := log_nonneg (by simp)
  have hlog : log s.card ≤ log (1+s.card) := by
    rcases Nat.eq_zero_or_pos s.card with he|he
    · simp [he]
    · exact log_le_log (by positivity) (le_add_of_nonneg_left zero_le_one)
  have hw : 0 ≤ ∑ i ∈ s, rationalCost (d i) := sum_nonneg fun i _ => rationalCost_nonneg _
  have hs := (sum_le_sum (s := s) fun i _ => height_rational K (d i)).trans
    (le_mul_of_one_le_right hw hN)
  have h₁ := le_mul_of_one_le_right ht hN
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (hlog.trans h₁) hs)
    (by norm_num : (0:ℝ) ≤ 2)
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add hH (mul_le_mul_of_nonneg_left
    (add_le_add hH h₁) (Nat.cast_nonneg (α := ℝ) s.card))) (Nat.cast_nonneg (α := ℝ) s.card)
  refine (add_le_add h₂ h₃).trans_eq ?_
  unfold leadingConstant
  ring

def criticalConstant (s : Finset ι) (d : ι → ℚ) (L : ℝ) : ℝ :=
  (9 + 2*s.card) * totalConstant s d L +
    (25*L) * (2*(81*L+2) + leadingConstant s d L)

variable [Fintype α] {F : α → Type*} [∀ r, Field (F r)] [∀ r, NumberField (F r)]
  {t u : ∀ r, F r}

theorem critical_height (e : ∀ r, F r →+* K)
    (ha : Set.InjOn a s) (hc : ∀ i ∈ s, d i ≠ 0)
    (hinj : Function.Injective (fun r => (e r (t r),e r (u r))))
    (hg : ∀ r, IntermediateField.adjoin ℚ {t r,u r} = ⊤)
    (h : ∀ r, Centre s a b (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r))
    (hH : 0 ≤ H) (hn : ∀ i ∈ s, ‖(a i : ℂ)‖ ≤ exp H)
    (hm : ∀ i ∈ s, ‖(b i : ℂ)‖ ≤ exp H)
    {j : α → ℕ} (hj : ∀ r, j r ≤ s.card)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hM : M ≤ N) (hN : 1 ≤ log N) (hpos : 0 < N) (hBC : (B:ℝ)*C ≤ L*M)
    (hfreq : H ≤ L*log N) :
    (Fintype.card α:ℝ) ≤ (25*L)*M ∧
    (∑ r, (D.mass (t r) (u r) + logRootDiscr (F r) +
      (pointHeight (transverse s a b (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r)) +
       pointHeight (jet s a (weight a b (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r))
         (j r))))) ≤ criticalConstant s d L * M * log N := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hm0 : 0 ≤ L*M := (by positivity : (0:ℝ) ≤ B*C).trans hBC
  have hm1 : 0 ≤ M := nonneg_of_mul_nonneg_right hm0 hl
  obtain ⟨hcard,hs⟩ := D.coordinates e ha hc hinj h hH hn
  have harea := area_le hB hC hBC
  have hα := (Nat.cast_le.mpr hcard).trans harea
  refine ⟨hα,?_⟩
  have ht : D.total d H ≤ totalConstant s d L * M * log N := by
    simpa only [total_rat] using D.total_le (K := K) d hB hC hL hM hN hpos hBC hfreq
  have hlog : log (((4*B+1)*(4*C+1) : ℕ) : ℝ) ≤ (81*L+2)*log N := by
    refine (log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)).trans ?_
    exact log_size_le hL hM hN hpos (Nat.cast_nonneg _) (harea.trans (by nlinarith))
  have h₁ (r : α) := add_le_add
    (D.residue_cost ha hc (hg r) (h r)) (D.derivative_and_jet (h r) hH hn hm (hj r))
  have h₂ (r : α) := leadingCost_le (K := F r) s d hN hfreq
  let A := 9 + 2*(s.card:ℝ)
  let R := 2*(81*L+2) + leadingConstant s d L
  have h₃ (r : α) : D.mass (t r) (u r) + logRootDiscr (F r) +
      (pointHeight (transverse s a b (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r)) +
       pointHeight (jet s a (weight a b (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r))
         (j r))) ≤ A * D.mass (t r) (u r) + R * log N := by
    unfold A R
    linarith only [h₁ r,h₂ r,hlog]
  refine (sum_le_sum (fun r _ => h₃ r)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
  have hn0 : 0 ≤ log N := zero_le_one.trans hN
  have hr : 0 ≤ R := add_nonneg (by positivity) (leadingConstant_nonneg s d hL)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hs.trans ht) (by unfold A; positivity))
    (mul_le_mul_of_nonneg_right hα (mul_nonneg hr hn0))).trans_eq ?_
  unfold criticalConstant A R
  ring

end Schinzel.Critical.Chart
