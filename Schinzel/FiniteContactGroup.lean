module

public import Schinzel.FiniteContactGood
public import Schinzel.FiniteGauss

@[expose] public section

/-!
# Charging a critical value once

Distinct assigned roots may belong to a large group. Factoring out the
zero at the centre first gives a single bound for the whole group in
terms of the first nonzero coefficient and the Gauss norm. No splitting
assumption on the residual factor is needed.
-/

namespace Schinzel.FiniteContact

open Polynomial Finset FiniteJet

variable {K ι κ : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {P : K[X]} {z : κ → K} {j : ℕ}
include hv

/-- Remove each selected linear factor once. -/
theorem product_roots (S : Finset κ) (hinj : Set.InjOn z S)
    (hr : ∀ i ∈ S, P.eval (z i) = 0) (hnear : ∀ i ∈ S, v (z i) ≤ 1) :
    v (P.coeff 0) ≤ (∏ i ∈ S, v (z i)) * P.gaussNorm v 1 := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    simpa using P.le_gaussNorm v (zero_le_one : (0:ℝ) ≤ 1) 0
  | @insert i S hi ih =>
    have hmem := mem_insert_self i S
    obtain ⟨D,rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr (hr i hmem))
    have hinj' : Set.InjOn z S := hinj.mono (fun _ h => mem_insert_of_mem h)
    have hr' (l : κ) (hl : l ∈ S) : D.eval (z l) = 0 := by
      have he := hr l (mem_insert_of_mem hl)
      rw [eval_mul,eval_sub,eval_X,eval_C] at he
      apply (mul_eq_zero.mp he).resolve_left
      exact sub_ne_zero.mpr fun h => hi (hinj (mem_insert_of_mem hl) hmem h ▸ hl)
    have hd := ih hinj' hr' (fun l hl => hnear l (mem_insert_of_mem hl))
    rw [coeff_zero_eq_eval_zero,eval_mul,eval_sub,eval_X,eval_C,zero_sub,map_mul,v.map_neg,
      ← coeff_zero_eq_eval_zero,prod_insert hi,gaussNorm_mul hv zero_lt_one,
      gaussNorm_X_sub_C,max_eq_left (hnear i hmem),one_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (v.nonneg _)

/-- The same inequality with the multiplicity at zero removed. -/
theorem product_roots_order (S : Finset κ) (hinj : Set.InjOn z S)
    (hr : ∀ i ∈ S, P.eval (z i) = 0) (hnear : ∀ i ∈ S, v (z i) ≤ 1)
    (hnz : ∀ i ∈ S, z i ≠ 0) (horder : ∀ k < j, P.coeff k = 0) :
    v (P.coeff j) ≤ (∏ i ∈ S, v (z i)) * P.gaussNorm v 1 := by
  obtain ⟨D,rfl⟩ := X_pow_dvd_iff.mpr horder
  have hr' (i : κ) (hi : i ∈ S) : D.eval (z i) = 0 := by
    have he := hr i hi
    rw [eval_mul,eval_pow,eval_X] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (hnz i hi))
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,gaussNorm_mul hv zero_lt_one,
    X_pow_eq_monomial,gaussNorm_monomial,map_one,one_pow,one_mul,one_mul]
  exact product_roots hv S hinj hr' hnear

variable {s : Finset ι} {a b : ι → ℤ} {c : ι → K} {m : ℤ} {t u : K} {B : ℝ}

/-- After restoring t^m the Gauss norm is at most the largest
absolute value of any unshifted term. -/
theorem translated_norm (hm : ∀ i ∈ s, m ≤ a i) (ht : t ≠ 0)
    (hB : 0 ≤ B) (hw : ∀ i ∈ s, v (c i * t ^ a i) ≤ B) :
    v (t^m) * (translated (slice s a c m) t).gaussNorm v 1 ≤ B := by
  obtain ⟨k,hk⟩ := (translated (slice s a c m) t).exists_eq_gaussNorm v 1
  rw [hk,one_pow,mul_one,← map_mul,coeff_slice hm ht]
  apply bound_sum hv hB
  intro i hi
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) (integral_int hv _)).trans (hw i hi)

/-- A group of roots near t, expressed in the distance |t/x - 1|.
The bound at the centre is for the unshifted Laurent expression. -/
theorem grouped (hm : ∀ i ∈ s, m ≤ a i) (ht : t ≠ 0)
    (hB : 0 < B) (hw : ∀ i ∈ s, v (c i * t ^ a i) ≤ B)
    (S : Finset κ) {x : κ → K} (hinj : Set.InjOn x S)
    (hr : ∀ i ∈ S, ∑ l ∈ s, c l * x i ^ a l = 0)
    (hnear : ∀ i ∈ S, v (x i / t - 1) < 1) (hnz : ∀ i ∈ S, x i ≠ t)
    (horder : ∀ k < j, (translated (slice s a c m) t).coeff k = 0)
    (hlead : (translated (slice s a c m) t).coeff j ≠ 0) :
    ∑ i ∈ S, -Real.log (v (t / x i - 1)) ≤ Real.log B -
      Real.log (v (t ^ m * (translated (slice s a c m) t).coeff j)) := by
  let z := fun i => x i / t - 1
  have hn (i : κ) (hi : i ∈ S) : z i ≠ 0 :=
    sub_ne_zero.mpr (fun h => hnz i hi ((div_eq_one_iff_eq ht).mp h))
  have hr' (i : κ) (hi : i ∈ S) : (translated (slice s a c m) t).eval (z i) = 0 := by
    have hx : x i ≠ 0 := by
      intro h
      have hu := unit_of_near hv (hnear i hi)
      simp [h] at hu
    rw [translated,eval_comp,eval_mul,eval_C,eval_add,eval_one,eval_X,show z i = _ from rfl,
      add_sub_cancel,mul_div_cancel₀ _ ht]
    exact root_slice hm hx (hr i hi)
  have hinj' : Set.InjOn z S := by
    intro i hi l hl he
    exact hinj hi hl (div_left_inj₀ ht |>.mp (sub_left_inj.mp he))
  have hp := product_roots_order hv S hinj' hr' (fun i hi => (hnear i hi).le) hn horder
  have hp' : v (t ^ m * (translated (slice s a c m) t).coeff j) ≤
      (∏ i ∈ S, v (z i)) * B := by
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_left hp (v.nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (translated_norm hv hm ht hB.le hw)
      (prod_nonneg (fun _ _ => v.nonneg _))
  have hpos (i : κ) (hi : i ∈ S) : 0 < v (z i) := v.pos (hn i hi)
  have hl := Real.log_le_log (v.pos (mul_ne_zero (zpow_ne_zero _ ht) hlead)) hp'
  rw [Real.log_mul (prod_pos hpos).ne' hB.ne', Real.log_prod (fun i hi => (hpos i hi).ne')] at hl
  have hd (i : κ) (hi : i ∈ S) : v (t / x i - 1) = v (z i) := by
    rw [← inv_div]
    exact inv_distance (unit_of_near hv (hnear i hi))
  rw [sum_congr rfl (fun i hi => congrArg (fun r => -Real.log r) (hd i hi)),sum_neg_distrib]
  linarith only [hl]

end Schinzel.FiniteContact
