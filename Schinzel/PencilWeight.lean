module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Schinzel.ArchJetHeight
public import Schinzel.RamHeightCritical
public import Schinzel.PencilHeight

@[expose] public section

/-!
# The coefficient cost of the critical-point pencil

A single set of bounds works for every order of contact. At finite
places all binomial multipliers are integral. At infinity one factor
common to all columns suffices, independently of the number of terms.
-/

namespace Schinzel.Critical.Pencil
open Finset Real NumberField Module
variable {K ι : Type*} [Field K] [NumberField K] {s : Finset ι} {a : ι → ℤ}

private theorem local_support (x : K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => max 1 (v x)) := by
  by_cases hx : x = 0
  · simp [hx, Function.HasFiniteMulSupport, Function.mulSupport]
  exact (FinitePlace.hasFiniteMulSupport hx).subset fun v hv h =>
    hv (by simp [show v x = 1 from h])

private theorem log_support {f : FinitePlace K → ℝ} (h : Function.HasFiniteMulSupport f) :
    Function.HasFiniteSupport (fun v => log (f v)) :=
  h.subset fun v hv he => hv (by simp [show f v = 1 from he])

private theorem coeff_height (s : Finset ι) (c : ι → K) (H : ℝ) :
    pencilHeight (fun w : InfinitePlace K => (∏ i ∈ s, max 1 (w (c i))) * exp H)
      (fun v : FinitePlace K => ∏ i ∈ s, max 1 (v (c i))) =
      (∑ i ∈ s, pointHeight (c i)) + H := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [pencilHeight,prod_empty,one_mul,log_exp,log_one,finsum_zero,add_zero,
      sum_empty,zero_add,← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast finrank_pos.ne')
  | @insert i s hi ih =>
    have h (x : ℝ) : 0 < max 1 x := lt_max_of_lt_left zero_lt_one
    have hl (w : InfinitePlace K) :
        log ((∏ j ∈ insert i s, max 1 (w (c j))) * exp H) =
        log (max 1 (w (c i))) + log ((∏ j ∈ s, max 1 (w (c j))) * exp H) := by
      rw [prod_insert hi,mul_assoc,log_mul (h _).ne'
        (mul_pos (prod_pos fun j _ => h _) (exp_pos _)).ne']
    have hf (v : FinitePlace K) :
        log (∏ j ∈ insert i s, max 1 (v (c j))) =
        log (max 1 (v (c i))) + log (∏ j ∈ s, max 1 (v (c j))) := by
      rw [prod_insert hi,log_mul (h _).ne' (prod_pos fun j _ => h _).ne']
    rw [sum_insert hi,add_assoc,← ih,pencilHeight,pencilHeight,pointHeight,
      NumberField.logHeight₁_eq]
    simp only [hl,hf,mul_add,sum_add_distrib,
      finsum_add_distrib (log_support (local_support (c i))) (log_support
        (Function.HasFiniteMulSupport.prod (fun j => local_support (c j)) s)),
      fun w : InfinitePlace K => posLog_eq_log_max_one (x := w (c i)) (w.val.nonneg _),
      fun v : FinitePlace K => posLog_eq_log_max_one (x := v (c i)) (v.val.nonneg _)]
    rw [← add_div,add_add_add_comm]
/-- Uniform bounds for the original equation and every jet used to
separate critical points. The height is absolute, including after
extension to a common field of definition. -/
theorem exists_weight (c : ι → K) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, ‖(a i : ℂ)‖ ≤ exp H) :
    ∃ (u : InfinitePlace K → ℝ) (v : FinitePlace K → ℝ),
      (∀ w, 1 ≤ u w) ∧ (∀ w, 1 ≤ v w) ∧ Function.HasFiniteMulSupport v ∧
      (∀ w : InfinitePlace K, ∀ i ∈ s, w (c i) ≤ u w) ∧
      (∀ w : FinitePlace K, ∀ i ∈ s, w (c i) ≤ v w) ∧
      (∀ k ≤ s.card, ∀ w : InfinitePlace K, ∀ i ∈ s, w (jetCoeff a c k i) ≤ u w) ∧
      (∀ k ≤ s.card, ∀ w : FinitePlace K, ∀ i ∈ s, w (jetCoeff a c k i) ≤ v w) ∧
      pencilHeight u v ≤ (∑ i ∈ s, pointHeight (c i)) + s.card * (H + log (1+s.card)) := by
  let T : ℝ := s.card * (H + log (1+s.card))
  have ht : 1 ≤ exp T := one_le_exp_iff.mpr
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hH (log_nonneg (by simp))))
  have hl (f : ι → ℝ) (i : ι) (hi : i ∈ s) : f i ≤ ∏ j ∈ s, max 1 (f j) := by
    classical
    rw [← Finset.mul_prod_erase s _ hi]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _))
      (one_le_prod₀ (fun _ _ => le_max_left _ _)))
  refine ⟨_,_,?_,?_,Function.HasFiniteMulSupport.prod (fun j => local_support (c j)) s,
    ?_,?_,?_,?_,(coeff_height s c T).le⟩
  · intro w
    exact one_le_mul_of_one_le_of_one_le (one_le_prod₀ fun _ _ => le_max_left _ _) ht
  · intro w
    exact one_le_prod₀ fun _ _ => le_max_left _ _
  · intro w i hi
    exact (hl (w ∘ c) i hi).trans (le_mul_of_one_le_right
      (zero_le_one.trans (one_le_prod₀ fun _ _ => le_max_left _ _)) ht)
  · exact fun w i hi => hl (w ∘ c) i hi
  · intro k hk w i hi
    rw [jetCoeff,map_mul,InfinitePlace.map_intCast]
    have h := Arch.log_choose hH (ha i hi) hk
    rw [posLog_eq_log_max_one (norm_nonneg _)] at h
    exact mul_le_mul (hl (w ∘ c) i hi) ((le_max_right _ _).trans
      ((log_le_iff_le_exp (lt_max_of_lt_left zero_lt_one)).mp h)) (norm_nonneg _)
      (zero_le_one.trans (one_le_prod₀ fun _ _ => le_max_left _ _))
  · intro k _ w i hi
    rw [jetCoeff,map_mul]
    refine (mul_le_of_le_one_right (w.val.nonneg _) ?_).trans (hl (w ∘ c) i hi)
    exact (show IsNonarchimedean w.val from FinitePlace.add_le w).apply_intCast_le_one
      (map_zero_le w.val 1) (map_one w.val) (map_neg_eq_map w.val)

end Schinzel.Critical.Pencil
