module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Solving the logarithmic grid equation

The branch logarithm g need only be controlled in the closed disc
about the chosen grid angle. Applying the contraction theorem there
retains the same index k throughout the iteration.
-/

noncomputable section
namespace Schinzel.Grid
open Metric
open scoped Real NNReal

variable {B : ℕ} [NeZero B] {k j : ZMod B} {g : ℂ → ℂ} {t : ℂ} {R D : ℝ}

/-- Use the representatives 0,…,B−1 throughout the construction. -/
def gridAngle (k : ZMod B) : ℝ := 2 * π * k.val / B

/-- The logarithmic equation, before exponentiating. -/
def GridEquation (k : ZMod B) (g : ℂ → ℂ) (t : ℂ) : Prop :=
  (B : ℂ) * (t * Complex.I) = g t + k.val * (2 * π * Complex.I)

private def gridStep (k : ZMod B) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (gridAngle k : ℂ) + g z / ((B : ℂ) * Complex.I)

private theorem gridStep_fixed_iff :
    Function.IsFixedPt (gridStep k g) t ↔ GridEquation k g t := by
  have hb : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hd : (B : ℂ) * Complex.I ≠ 0 := mul_ne_zero hb Complex.I_ne_zero
  have he : (gridAngle k : ℂ) * ((B : ℂ) * Complex.I) = k.val * (2 * π * Complex.I) := by
    unfold gridAngle
    push_cast
    field_simp
  change (gridAngle k : ℂ) + g t / ((B : ℂ) * Complex.I) = t ↔ _
  rw [← mul_left_inj' hd, add_mul, div_mul_cancel₀ _ hd, he, add_comm,
    mul_left_comm t (B : ℂ), eq_comm]
  rfl

/-- The derivative bound is only required on the same closed disc as
the bound on the logarithm. No strictness is needed for the latter. -/
theorem gridEquation_unique (k : ZMod B) (g : ℂ → ℂ) (hR : 0 ≤ R) (hD : D < B)
    (hdiff : ∀ z ∈ closedBall (gridAngle k : ℂ) R, DifferentiableAt ℂ g z)
    (hder : ∀ z ∈ closedBall (gridAngle k : ℂ) R, ‖deriv g z‖ ≤ D)
    (hsize : ∀ z ∈ closedBall (gridAngle k : ℂ) R, ‖g z‖ ≤ B * R) :
    ∃! t : ℂ, t ∈ closedBall (gridAngle k : ℂ) R ∧ GridEquation k g t := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  let s := closedBall (gridAngle k : ℂ) R
  have hcen : (gridAngle k : ℂ) ∈ s := mem_closedBall_self hR
  have hnon := (norm_nonneg _).trans (hder _ hcen)
  let K : ℝ≥0 := ⟨D / B, div_nonneg hnon hb.le⟩
  let f := gridStep k g
  have hf : Set.MapsTo f s s := by
    intro z hz
    change dist (gridStep k g z) (gridAngle k : ℂ) ≤ R
    rw [gridStep, add_comm, dist_add_self_left,
      norm_div, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one, div_le_iff₀ hb, mul_comm R]
    exact hsize z hz
  have hcon : ContractingWith K (hf.restrict f s s) := by
    refine ⟨show D / (B : ℝ) < 1 from (div_lt_one hb).mpr hD, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (gridStep k g x.val) (gridStep k g y.val) ≤ (D / B) * dist x.val y.val
    rw [gridStep, gridStep, dist_add_left, dist_eq_norm, ← sub_div, norm_div, norm_mul,
      Complex.norm_natCast, Complex.norm_I, mul_one, dist_eq_norm, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le hdiff hder y.property x.property)
      hb.le
  obtain ⟨t, ht, he, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hf
    hcon hcen (edist_ne_top _ _)
  refine ⟨t, ⟨ht, gridStep_fixed_iff.mp he⟩, ?_⟩
  rintro z ⟨hz, hez⟩
  have h₁ : Function.IsFixedPt (hf.restrict f s s) (⟨z, hz⟩ : s) :=
    Subtype.ext (gridStep_fixed_iff.mpr hez)
  have h₂ : Function.IsFixedPt (hf.restrict f s s) (⟨t, ht⟩ : s) := Subtype.ext he
  exact congrArg Subtype.val (hcon.fixedPoint_unique' h₁ h₂)

/-- The imaginary part controls the shift in angle, independently of
the bound on the real part of the branch logarithm. -/
theorem GridEquation.real_shift (he : GridEquation k g t) :
    t.re - gridAngle k = (g t).im / B := by
  have hb : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have h := congrArg Complex.im he
  simp [Complex.mul_im, Complex.mul_re, -ZMod.natCast_val] at h
  rw [gridAngle]
  field_simp
  linarith

theorem GridEquation.angle_bound (he : GridEquation k g t) {A : ℝ} (ha : |(g t).im| ≤ A) :
    |t.re - gridAngle k| ≤ A / B := by
  rw [he.real_shift, abs_div, abs_of_nonneg (show 0 ≤ (B : ℝ) from Nat.cast_nonneg B)]
  exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg _)

omit [NeZero B] in
theorem GridEquation.exponential (he : GridEquation k g t) :
    Complex.exp (t * Complex.I) ^ B = Complex.exp (g t) := by
  rw [← Complex.exp_nat_mul, he, Complex.exp_add, Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]

theorem GridEquation.index_eq (hk : GridEquation k g t) (hj : GridEquation j g t) : k = j := by
  have hp : 2 * (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have h : (k.val : ℂ) = j.val := mul_right_cancel₀ hp (add_left_cancel (hk.symm.trans hj))
  exact ZMod.val_injective B (Nat.cast_injective (R := ℂ) h)

end Schinzel.Grid
