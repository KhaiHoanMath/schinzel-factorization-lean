module

public import Schinzel.GridNear
public import Schinzel.GridWeighted

@[expose] public section

/-!
# Energy and rounding errors

Only a bounded range of input frequencies contributes to the outputs.
The main term is estimated with reciprocal weights. Each of the two
errors costs at most the largest weight on the output range.
-/

noncomputable section
namespace Schinzel.Grid
open Finset
variable {B q : ℕ} [NeZero B] {ι : Type*}

def low (B q : ℕ) [NeZero B] : Finset (ZMod B) := univ.filter fun j => q * radius j ≤ 2*B

def invFreq (q : ℕ) (j : ZMod B) : ℝ :=
  if q * radius j ≤ 2*B then 1 / ((q : ℝ) * radius j) else 0

omit [NeZero B] in
theorem invFreq_nonneg (q : ℕ) (j : ZMod B) : 0 ≤ invFreq q j := by
  unfold invFreq
  split <;> positivity

def weightedMass (q : ℕ) (f : ZMod B → ℂ) : ℝ := ∑ j, invFreq q j * ‖f j‖ ^ 2

def loss (q : ℕ) (g f : ZMod B → ℂ) : ℝ :=
  ∑ j ∈ low B q, ‖g j - f j‖ ^ 2

private theorem three_term (x y z : ℂ) :
    ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 4 * ‖y - z‖ ^ 2 + 4 * ‖z‖ ^ 2 := by
  have two (a b : ℂ) : ‖a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h := norm_add_le (a-b) b
    rw [sub_add_cancel] at h
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖a-b‖ - ‖b‖)]
  linarith only [two x y, two y z]

private theorem sum_over_outputs (u : ZMod B → ℂ)
    (S : Finset ι) (r : ι → ZMod B) (hr : Set.InjOn r S) :
    (∑ i ∈ S, ‖u (r i)‖^2) ≤ ∑ j, ‖u j‖^2 := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun j => ‖u j‖ ^ 2)
    (subset_univ (S.image r)) (fun _ _ _ => sq_nonneg _)
  rwa [sum_image hr] at h

/-- Compare a target with the convolution of a completed signal.
The zero input must vanish whenever it contributes to a retained output. -/
theorem round_compare (q : ℕ) (x g f c : ZMod B → ℂ) (S : Finset ι) (r : ι → ZMod B)
    (hr : Set.InjOn r S) (w : ι → ℝ) {M C A : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ M)
    (hc : ∀ k, ‖transform univ c k‖ ≤ 2)
    (ha : (∑ j, ‖x j - circular c g j‖ ^ 2) ≤ A)
    (h : ∀ i ∈ S, ∀ l, c l ≠ 0 → q * radius (r i + l) ≤ 2*B ∧
      (r i + l = 0 → f 0 = 0) ∧ (r i + l ≠ 0 → w i ≤ C * invFreq q (r i + l))) :
    (∑ i ∈ S, w i * ‖x (r i)‖ ^ 2) ≤
      2*M*A + 16*M*loss q g f + 16*C*weightedMass q f := by
  let v := fun j : ZMod B => if j = 0 ∧ f 0 = 0 then M else C * invFreq q j
  have hv (j) : 0 ≤ v j := by
    unfold v
    split
    · exact hM
    · exact mul_nonneg hC (invFreq_nonneg ..)
  have he (j) : v j * ‖f j‖^2 = C * (invFreq q j * ‖f j‖^2) := by
    unfold v
    split
    · rename_i a
      simp [a.1, a.2]
    · rw [mul_assoc]
  have main := circular_weighted f hc S r hr w v (fun i hi => (hw i hi).1) hv
    (fun i hi l hl => by
      unfold v
      by_cases e : r i + l = 0
      · rw [ite_eq_left (And.intro e ((h i hi l hl).2.1 e))]
        exact (hw i hi).2
      · simp only [e, false_and, ite_false]
        exact (h i hi l hl).2.2 e)
  simp_rw [he, ← mul_sum] at main
  have err := circular_restricted (fun j => g j - f j) hc S r hr (low B q)
    (fun i hi l hl => mem_filter.mpr ⟨mem_univ _, (h i hi l hl).1⟩)
  have sub (j) : circular c (fun t => g t - f t) j = circular c g j - circular c f j := by
    simp only [circular, mul_sub, sum_sub_distrib]
  simp_rw [sub] at err
  have tail := (sum_over_outputs (fun j => x j - circular c g j) S r hr).trans ha
  calc
    _ ≤ ∑ i ∈ S, (2*M*‖x (r i) - circular c g (r i)‖^2 +
        4*M*‖circular c g (r i) - circular c f (r i)‖^2 +
        4*(w i * ‖circular c f (r i)‖^2)) := by
      apply sum_le_sum
      intro i hi
      have hh := mul_le_mul_of_nonneg_left (three_term (x (r i)) (circular c g (r i))
        (circular c f (r i))) (hw i hi).1
      refine hh.trans ?_
      linarith only [mul_le_mul_of_nonneg_right (hw i hi).2
        (sq_nonneg ‖x (r i) - circular c g (r i)‖),
        mul_le_mul_of_nonneg_right (hw i hi).2
          (sq_nonneg ‖circular c g (r i) - circular c f (r i)‖)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      unfold loss weightedMass
      linarith only [mul_le_mul_of_nonneg_left tail hM, mul_le_mul_of_nonneg_left err hM, main]

end Schinzel.Grid
