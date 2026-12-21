module

public import Schinzel.FiniteContactLarge
public import Schinzel.FiniteContactEliminate

@[expose] public section

/-!
# The unit bidisc

An integral polynomial is 1-Lipschitz on the unit bidisc. In particular
the normalized transverse derivative stays a unit on the open bidisc.
This lets us turn the elimination identity into a uniform bound.
-/

namespace Schinzel.FiniteContact

open Polynomial Finset

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {x y x' y' : K} {P : K[X]} {F : Polynomial K[X]} {ρ : ℝ}

theorem atPoint_left (F : Polynomial K[X]) (x y : K) :
    atPoint F x y = (F.eval (C y)).eval x := by
  simpa only [eval_C] using atPoint_graph F (C y) x

theorem atPoint_right (F : Polynomial K[X]) (x y : K) :
    atPoint F x y = (F.map (evalRingHom x)).eval y := (eval_map _ _).symm

theorem atPoint_origin (F : Polynomial K[X]) :
    atPoint F 0 0 = (F.coeff 0).coeff 0 := by
  rw [atPoint_left,map_zero,← coeff_zero_eq_eval_zero F,← coeff_zero_eq_eval_zero]

theorem atPoint_mul (F G : Polynomial K[X]) (x y : K) :
    atPoint (F*G) x y = atPoint F x y * atPoint G x y :=
  map_mul (eval₂RingHom (evalRingHom x) y) F G

theorem atPoint_add (F G : Polynomial K[X]) (x y : K) :
    atPoint (F+G) x y = atPoint F x y + atPoint G x y :=
  map_add (eval₂RingHom (evalRingHom x) y) F G

theorem atPoint_pow (F : Polynomial K[X]) (n : ℕ) (x y : K) :
    atPoint (F^n) x y = atPoint F x y ^ n :=
  map_pow (eval₂RingHom (evalRingHom x) y) F n

theorem atPoint_map_C (P : K[X]) (x y : K) : atPoint (P.map C) x y = P.eval y := by
  rw [atPoint,eval₂_map, show (evalRingHom x).comp C = RingHom.id K from
    RingHom.ext fun _ => eval_C,eval₂_id]

theorem bounded_C (h : v x ≤ 1) : Bounded v (C x) := by
  intro i
  rw [coeff_C]
  split
  · exact h
  simp

include hv

private theorem pow_variation (hx : v x ≤ 1) (hy : v y ≤ 1) (n : ℕ) :
    v (x^n-y^n) ≤ v (x-y) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,sub_self,map_zero]; exact v.nonneg _
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by ring]
    refine (hv _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (v.nonneg _) hx).trans ih
    · rw [map_mul,map_pow]
      exact mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) hy)

theorem Bounded.lipschitz (hp : Bounded v P) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    v (P.eval x - P.eval y) ≤ v (x-y) := by
  rw [eval_eq_sum_range,eval_eq_sum_range,← sum_sub_distrib]
  apply bound_sum hv (v.nonneg _)
  intro i _
  rw [← mul_sub,map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hp _)).trans (pow_variation hv hx hy i)

theorem Bounded₂.specialize (hf : Bounded₂ v F) (hx : v x ≤ 1) :
    Bounded v (F.map (evalRingHom x)) := by
  intro i
  rw [coeff_map]
  exact (hf i).eval hv hx

theorem Bounded₂.lipschitz (hf : Bounded₂ v F) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (hx' : v x' ≤ 1) (hy' : v y' ≤ 1) :
    v (atPoint F x y - atPoint F x' y') ≤ max (v (x-x')) (v (y-y')) := by
  rw [← sub_add_sub_cancel _ (atPoint F x' y)]
  refine (hv _ _).trans (max_le_max ?_ ?_)
  · rw [atPoint_left,atPoint_left]
    exact (hf.subst hv (bounded_C hy)).lipschitz hv hx hx'
  · rw [atPoint_right,atPoint_right]
    exact (hf.specialize hv hx').lipschitz hv hy hy'

theorem Normal.unit_dy (hf : Normal v F) (hx : v x < 1) (hy : v y < 1) :
    v (atPoint F.derivative x y) = 1 := by
  have hh := (hf.integral.dy hv).lipschitz hv hx.le hy.le
    (x' := 0) (y' := 0) (by simp) (by simp)
  rw [atPoint_origin,coeff_derivative] at hh
  simp only [Nat.cast_zero,zero_add,mul_one,hf.unitY,sub_zero] at hh
  exact unit_of_near hv (hh.trans_lt (max_lt hx hy))

theorem Normal.specialization_ne_zero (hf : Normal v F) (h0 : F.coeff 0 ≠ 0)
    (hy : v y < 1) : F.eval (C y) ≠ 0 := by
  by_cases he : y = 0
  · rwa [he,map_zero,← coeff_zero_eq_eval_zero]
  let Q := F.map (evalRingHom (0:K))
  have hq (i : ℕ) : Q.coeff i = (F.coeff i).coeff 0 := by
    rw [show Q = _ from rfl,coeff_map,coeff_zero_eq_eval_zero]
    rfl
  have hv' := linear_dominates hv ((hq 0).trans hf.zero)
    (hf.integral.specialize hv (by simp))
    (z := y) (by rwa [hq 1,hf.unitY,map_one])
  rw [hq 1,hf.unitY,map_one,one_mul] at hv'
  have hpos : 0 < v (atPoint F 0 y) := by
    rw [atPoint_right]
    exact hv'.trans_gt (v.pos he)
  intro hz
  rw [atPoint_left,hz,eval_zero,map_zero] at hpos
  exact lt_irrefl _ hpos

private theorem gauss_eval_le (P : K[X]) (hx : v x ≤ 1) :
    v (P.eval x) ≤ P.gaussNorm v 1 := by
  rw [eval_eq_sum_range]
  apply bound_sum hv (P.gaussNorm_nonneg v zero_le_one)
  intro i _
  rw [map_mul,map_pow]
  refine (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) hx)).trans ?_
  simpa only [one_pow,mul_one] using P.le_gaussNorm v (zero_le_one : (0:ℝ) ≤ 1) i

theorem point_majorant (F : Polynomial K[X]) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : K, v x ≤ 1 → v y ≤ 1 → v (atPoint F x y) ≤ B := by
  obtain ⟨i,_,hi⟩ := exists_max_image (range (F.natDegree+1))
    (fun j => (F.coeff j).gaussNorm v 1) (by simp)
  refine ⟨max 1 ((F.coeff i).gaussNorm v 1),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro x y hx hy
  rw [atPoint_right,eval_eq_sum_range]
  apply bound_sum hv (zero_le_one.trans (le_max_left ..))
  intro j hj
  rw [coeff_map,map_mul,map_pow]
  refine (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) hy)).trans ?_
  refine (gauss_eval_le hv _ hx).trans ((hi j ?_).trans (le_max_right ..))
  exact mem_range.mpr ((mem_range.mp hj).trans_le (Nat.succ_le_succ natDegree_map_le))

/-- One polynomial in Y controls all sufficiently accurate common
zeros in the open bidisc. No global coprimality is required. -/
theorem eliminant_bound [CharZero K] (hf : Normal v F) :
    ∃ (D : K[X]) (B : ℝ), D ≠ 0 ∧ 0 < B ∧ ∀ x y : K, v x < 1 → v y < 1 →
      atPoint (dx F) x y = 0 → v (D.eval y) ≤ B * v (atPoint F x y) := by
  have hn : F ≠ 0 := by
    intro h
    have := hf.unitY
    simp [h] at this
  obtain ⟨D,n,U,V,hD,he⟩ := critical_eliminant F hn
  obtain ⟨B,hB,hm⟩ := point_majorant hv U
  refine ⟨D,B,hD,hB,?_⟩
  intro x y hx hy h
  have he' := congrArg (fun Q => v (atPoint Q x y)) he
  rw [atPoint_mul,atPoint_pow,atPoint_map_C,map_mul,map_pow,hf.unit_dy hv hx hy,
    one_pow,mul_one,atPoint_add,atPoint_mul,atPoint_mul,h,mul_zero,add_zero,map_mul] at he'
  exact he'.trans_le (mul_le_mul_of_nonneg_right (hm x y hx.le hy.le) (v.nonneg _))

end Schinzel.FiniteContact
