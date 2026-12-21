module

public import Schinzel.FiniteContactGroup

@[expose] public section

/-!
# Two elementary disc estimates

A polynomial whose constant coefficient is too small relative to
one other coefficient has a root in the open disc. Conversely a very
small value of a fixed polynomial forces proximity to a root. Only
splitting of ordinary polynomials is used.
-/

namespace Schinzel.FiniteContact

open Polynomial

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {ρ : ℝ}

private theorem gauss_linear_le {a : K} (_hr : 0 < ρ) (ha : ρ ≤ v a) :
    (X - C a).gaussNorm v ρ ≤ v a := by
  obtain ⟨i,he⟩ := (X - C a).exists_eq_gaussNorm v ρ
  rw [he,coeff_sub,coeff_X,coeff_C]
  split_ifs <;> subst_vars <;> simp_all [v.map_neg]

include hv

private theorem gauss_product_le (hr : 0 < ρ) (S : Multiset K)
    (h : ∀ x ∈ S, ρ ≤ v x) :
    (S.map (fun x => X - C x)).prod.gaussNorm v ρ ≤
      v ((S.map (fun x => X - C x)).prod.eval 0) := by
  induction S using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero,eval_one,map_one]
    simpa using (gaussNorm_C v ρ (1:K)).le
  | @cons x S ih =>
    have ht := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.map_cons,Multiset.prod_cons,gaussNorm_mul hv hr,eval_mul,eval_sub,
      eval_X,eval_C,zero_sub,map_mul,v.map_neg]
    exact mul_le_mul (gauss_linear_le hr (h x (Multiset.mem_cons_self ..))) ht
      (gaussNorm_nonneg _ _ hr.le) (v.nonneg _)

/-- A single nearby root suffices when a fixed factor in the estimate
is allowed. The argument works for arbitrary real radii. -/
theorem root_in_disc {P : K[X]} {k : ℕ} (hP : P.Splits) (hr : 0 < ρ)
    (h : v (P.coeff 0) < v (P.coeff k) * ρ ^ k) :
    ∃ x : K, P.eval x = 0 ∧ v x < ρ := by
  have hn : P ≠ 0 := by
    rintro rfl
    simp at h
  by_contra! he
  have hprod := gauss_product_le hv hr P.roots
    (fun x hx => he x (IsRoot.def.mp ((mem_roots hn).mp hx)))
  have hle : P.gaussNorm v ρ ≤ v (P.coeff 0) := by
    rw [coeff_zero_eq_eval_zero,hP.eq_prod_roots,gaussNorm_mul hv hr,gaussNorm_C,
      eval_mul,eval_C,map_mul]
    exact mul_le_mul_of_nonneg_left hprod (v.nonneg _)
  exact h.not_ge ((P.le_gaussNorm v hr.le k).trans hle)

omit hv

private theorem product_lower (v : AbsoluteValue K ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : K) (S : Multiset K) (h : ∀ z ∈ S, ε ≤ v (x-z)) :
    ε ^ S.card ≤ v (S.map (fun z => x-z)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons z S ih =>
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,map_mul,pow_succ']
    exact mul_le_mul (h z (Multiset.mem_cons_self ..))
      (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))) (pow_nonneg hε.le _) (v.nonneg _)

/-- Uniform proximity to a member of a finite set of algebraic roots. -/
theorem near_root (v : AbsoluteValue K ℝ) {P : K[X]} (hP : P.Splits)
    {ε : ℝ} (hε : 0 < ε) {x : K}
    (h : v (P.eval x) < v P.leadingCoeff * ε ^ P.roots.card) :
    ∃ z ∈ P.roots, v (x-z) < ε := by
  by_contra! he
  rw [hP.eval_eq_prod_roots,map_mul] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left (product_lower v hε x _ he) (v.nonneg _))

end Schinzel.FiniteContact
