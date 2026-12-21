module

public import Schinzel.GridSamplingIntegral
public import Schinzel.GridEnergy
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Moving the arguments

Interpolate the arguments in turns, keeping the same choice of lift
throughout each path. The simultaneous motion is estimated by sampling
the derivative polynomial at every intermediate time.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Real

variable {ι : Type*} {s : Finset ι} {x y : ι → ℝ} {M : ℝ} {J R : ℕ}

def pathTurn (x y : ι → ℝ) (t : ℝ) (i : ι) : ℝ := x i + t * (y i - x i)

def turnVelocity (x y : ℝ) : ℂ := Complex.I * ((2 * π * (y - x) : ℝ) : ℂ)

theorem unitTurn_pow (x : ℝ) (j : ℕ) :
    unitTurn x ^ j = unitTurn ((j : ℝ) * x) := by
  unfold unitTurn
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem unitTurn_pow_deriv (x y t : ℝ) (j : ℕ) (a : ℂ) :
    HasDerivAt (fun u : ℝ => a * unitTurn (x + u * (y-x)) ^ j)
      (turnVelocity x y * (j * a * unitTurn (x + t * (y-x)) ^ j)) t := by
  simp only [unitTurn_pow]
  unfold unitTurn
  have h : HasDerivAt (fun u : ℝ => 2 * π * (j * (x + u * (y-x))))
      (2 * π * (j * (y-x))) t := by
    simpa only [one_mul] using
      (((hasDerivAt_id' t).mul_const (y-x)).const_add x).const_mul (j : ℝ) |>.const_mul (2 * π)
  convert ((h.ofReal_comp.const_mul Complex.I).cexp.const_mul a) using 1
  unfold turnVelocity
  push_cast
  ring

def arcPoly (s : Finset ι) (x y : ι → ℝ) (J : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ Icc 1 J, a j * unitTurn (pathTurn x y t i)^j

def arcDeriv (s : Finset ι) (x y : ι → ℝ) (J : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, turnVelocity (x i) (y i) *
    ∑ j ∈ Icc 1 J, j * a j * unitTurn (pathTurn x y t i)^j

theorem arcPoly_deriv (s : Finset ι) (x y : ι → ℝ) (J : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (arcPoly s x y J a) (arcDeriv s x y J a t) t := by
  unfold arcPoly arcDeriv
  refine HasDerivAt.fun_sum (A := fun i u =>
    ∑ j ∈ Icc 1 J, a j * unitTurn (pathTurn x y u i)^j) (fun i _ => ?_)
  rw [mul_sum]
  exact HasDerivAt.fun_sum (A := fun j u => a j * unitTurn (pathTurn x y u i)^j)
    fun j _ => unitTurn_pow_deriv (x i) (y i) t j (a j)

theorem arcPoly_endpoints (s : Finset ι) (x y : ι → ℝ) (J : ℕ) (a : ℕ → ℂ) :
    arcPoly s x y J a 1 - arcPoly s x y J a 0 =
      ∑ j ∈ Icc 1 J, a j * ((∑ i ∈ s, unitTurn (y i)^j) - ∑ i ∈ s, unitTurn (x i)^j) := by
  simp only [arcPoly, pathTurn, one_mul, add_sub_cancel, zero_mul, add_zero]
  simp only [mul_sub, mul_sum]
  rw [sum_comm (s := s), sum_comm (s := s), sum_sub_distrib]

end Schinzel.Grid
