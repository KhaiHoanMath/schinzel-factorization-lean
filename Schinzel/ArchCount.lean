module

public import Schinzel.ArchExponential

@[expose] public section

/-!
# Uniform zero count for the backward exponential sum

For a zero in the unit disc, dividing by the corresponding linear
factor loses a factor of at most two at any point of the unit disc,
but gains a factor of four on the radius-five circle. Applying this
to each zero gives the count independently of all coefficients.
-/

namespace Schinzel.Arch
open Finset Metric Real

variable {ι : Type*} {s : Finset ι} {a c : ι → ℂ} {C : ℝ}
variable {κ : Type*} {u : Finset κ} {p : κ → ℂ}

theorem disc_zero_count {f : ℂ → ℂ} {w : ℂ} {M : ℝ} (hw : ‖w‖ ≤ 1)
    (hinj : Set.InjOn p u)
    (hzeros : ∀ i ∈ u, ‖p i‖ ≤ 1 ∧ f (p i) = 0)
    (hf : DifferentiableOn ℂ f (closedBall 0 5))
    (hb : ∀ z ∈ closedBall 0 5, ‖f z‖ ≤ M) :
    2^u.card * ‖f w‖ ≤ M := by
  classical
  induction u using Finset.induction_on generalizing f M with
  | empty =>
    simp only [card_empty, pow_zero, one_mul]
    exact hb _ (mem_closedBall_zero_iff.mpr (by linarith))
  | @insert i u hi ih =>
    have hmem := mem_insert_self i u
    obtain ⟨hn,hz⟩ := hzeros i hmem
    obtain ⟨hd,hb'⟩ := remove_bound hn (show (1:ℝ) < 5 by norm_num) hz hf hb
    have hu := ih (hinj.mono (subset_insert i u)) (fun j hj => by
      have hj' : j ∈ insert i u := mem_insert_of_mem hj
      refine ⟨(hzeros j hj').1, ?_⟩
      have he : (p j-p i) * dslope f (p i) (p j) = 0 :=
        (remove_eq hz _).trans (hzeros j hj').2
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr fun h =>
        hi ((hinj hj' hmem h) ▸ hj))) hd hb'
    have hn' : ‖w-p i‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    rw [card_insert_of_notMem hi, pow_succ, ← remove_eq hz w, norm_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn' (norm_nonneg _))
      (by positivity)).trans ?_
    linarith only [hu]

theorem max_moment_pos (hinj : Set.InjOn a s) (hne : ∃ i ∈ s, c i ≠ 0) :
    ∃ j < s.card, 0 < ‖moment s a c j‖ ∧
      ∀ k < s.card, ‖moment s a c k‖ ≤ ‖moment s a c j‖ := by
  obtain ⟨i,hi,hne⟩ := hne
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range s.card) (fun k => ‖moment s a c k‖)
    ⟨0,mem_range.mpr (card_pos.mpr ⟨_,hi⟩)⟩
  refine ⟨j,mem_range.mp hj,?_,fun k hk => hmax k (mem_range.mpr hk)⟩
  by_contra! h
  exact hne (coeff_zero_of_moments hinj (fun k hk =>
    norm_le_zero_iff.mp ((hmax k (mem_range.mpr hk)).trans h)) i hi)

/-- The bound depends on the number and the size of the frequencies,
but has no dependence on their pairwise distances. -/
theorem exponentialSum_zero_count (hC : 0 ≤ C) (ha : ∀ i ∈ s, ‖a i‖ ≤ C)
    (hinj : Set.InjOn a s) (hne : ∃ i ∈ s, c i ≠ 0)
    (hp : Set.InjOn p u)
    (hzeros : ∀ i ∈ u, ‖p i‖ ≤ 1 ∧ exponentialSum s a c (p i) = 0) :
    (u.card:ℝ) * log 2 ≤ log (s.card.factorial:ℝ) + (2*C+2)*5 := by
  obtain ⟨j,hj,hpos,hmax⟩ := max_moment_pos hinj hne
  let B := ‖moment s a c j‖
  have hd : DifferentiableOn ℂ (exponentialSum s a c) (closedBall 0 5) :=
    (exponentialSum_differentiable _ _ _).differentiableOn
  obtain ⟨w,hw,hwit⟩ := cauchy_witness (by norm_num : (0:ℝ) < 1) (by norm_num) hd j
  rw [exponentialSum_moment, one_pow, mul_one] at hwit
  have hm : 2^u.card * ‖exponentialSum s a c w‖ ≤ B * exp ((2*C+2)*5) := by
    refine disc_zero_count hw hp hzeros hd fun z hz => ?_
    exact (exponentialSum_bound hC ha hpos.le hmax z).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.mp hz) (by positivity))) hpos.le)
  have hfac : (j.factorial:ℝ) ≤ s.card.factorial := by
    exact_mod_cast Nat.factorial_le hj.le
  have hcnt : (2:ℝ)^u.card ≤ s.card.factorial * exp ((2*C+2)*5) := by
    apply le_of_mul_le_mul_right _ hpos
    refine (mul_le_mul_of_nonneg_left hwit (by positivity)).trans ?_
    change _ ≤ _ * B
    rw [mul_left_comm, mul_assoc _ (exp _)]
    apply (mul_le_mul hfac hm (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  have h := log_le_log (by positivity) hcnt
  rw [log_pow, log_mul (by exact_mod_cast (Nat.factorial_pos s.card).ne') (by positivity),
    log_exp] at h
  exact h

end Schinzel.Arch
