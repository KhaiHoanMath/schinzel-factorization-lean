module

public import Schinzel.FiniteContactScale

@[expose] public section

/-!
# Returning from the implicit coordinates to the torus

The Euler derivatives at the translated point can be read off before
undoing the monomial shifts. The identities are polynomial chain rules.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Polynomial Finset

variable {K ι : Type*} [Field K]

def moved (d e : ι → ℕ) (w : ι → K) (z u : K) (i : ι) : K := w i * z^d i * u^e i

private theorem dx_map_C (p : K[X]) : dx (p.map C) = 0 := by
  ext i : 2
  rw [dx_coeff,coeff_map,derivative_C,coeff_zero]

private theorem dx_sum (s : Finset ι) (P : ι → Polynomial K[X]) :
    dx (∑ i ∈ s, P i) = ∑ i ∈ s, dx (P i) := by
  ext i : 2
  simp only [dx_coeff,finsetSum_coeff,derivative_sum]

private theorem point_sum (s : Finset ι) (P : ι → Polynomial K[X]) (x y : K) :
    atPoint (∑ i ∈ s, P i) x y = ∑ i ∈ s, atPoint (P i) x y :=
  map_sum (eval₂RingHom (evalRingHom x) y) _ _

private theorem scaled_as_map (s : Finset ι) (d e : ι → ℕ) (w : ι → K) (A : K) :
    scaled s d e w A =
      ∑ i ∈ s, C (C ((A^2)⁻¹ * w i) * (1 + C (A^2) * X) ^ d i) *
        ((1+C A*X)^e i).map C := by
  simp [scaled]

private theorem eval_affine (a x : K) (n : ℕ) :
    ((1 + C a * X)^n).eval x = (1+a*x)^n := by simp

private theorem eval_affine_deriv (a x : K) (n : ℕ) :
    (1+a*x) * (((1 + C a * X)^n).derivative.eval x) = (1+a*x)^n * (n:K) * a := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow,Nat.add_sub_cancel]
    simp only [eval_mul,eval_C,eval_affine,derivative_add,derivative_one,derivative_C_mul,
      derivative_X,mul_one,zero_add,pow_succ]
    ring

theorem scaled_value (s : Finset ι) (d e : ι → ℕ) (w : ι → K) {A : K} (ha : A ≠ 0) (x y : K) :
    A^2 * atPoint (scaled s d e w A) x y =
      ∑ i ∈ s, moved d e w (1+A^2*x) (1+A*y) i := by
  rw [scaled_as_map,point_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [atPoint_mul,atPoint_map_C,atPoint_left,eval_C,eval_mul,eval_C,
    eval_affine,eval_affine,moved]
  field_simp

theorem scaled_horizontal (s : Finset ι) (d e : ι → ℕ) (w : ι → K)
    {A : K} (ha : A ≠ 0) (x y : K) :
    (1+A^2*x) * atPoint (dx (scaled s d e w A)) x y =
      ∑ i ∈ s, moved d e w (1+A^2*x) (1+A*y) i * (d i:K) := by
  rw [scaled_as_map,dx_sum,point_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dx_mul,dx_C,dx_map_C,mul_zero,add_zero,atPoint_mul,atPoint_map_C,atPoint_left,
    eval_C,derivative_C_mul,eval_mul,eval_C,eval_affine,← mul_assoc,mul_left_comm,
    eval_affine_deriv,moved]
  field_simp

theorem scaled_vertical (s : Finset ι) (d e : ι → ℕ) (w : ι → K)
    {A : K} (ha : A ≠ 0) (x y : K) :
    A * (1+A*y) * atPoint (scaled s d e w A).derivative x y =
      ∑ i ∈ s, moved d e w (1+A^2*x) (1+A*y) i * (e i:K) := by
  rw [scaled_as_map,derivative_sum,point_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul,derivative_map,atPoint_mul,atPoint_map_C,atPoint_left,eval_C,
    eval_mul,eval_C,eval_affine,mul_mul_mul_comm,eval_affine_deriv,moved]
  field_simp

end Schinzel.FiniteContact
