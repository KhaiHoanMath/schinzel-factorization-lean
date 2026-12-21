module

public import Schinzel.WittPlaces

@[expose] public section

/-!
# Numerical estimates in the lattice approximation

This module isolates the elementary real inequalities used after
transference and the choice of an auxiliary prime. No number-field
existence assertion is made here.
-/

namespace Schinzel.Witt

/-- From the dual minimum and the covering radius estimate to the
error tolerated in the scaled archimedean components. -/
theorem radius_bound {d M b μ r : ℝ} (hd : 0 < d)
    (hμ : Real.sqrt d * Real.exp (-M) ≤ μ) (hr : 0 ≤ r) (htr : μ*r ≤ d/2)
    (hb : 16*Real.sqrt d*Real.exp M ≤ b) : r ≤ b/8 := by
  have hm := (mul_le_mul_of_nonneg_right hμ hr).trans htr
  have he := mul_le_mul_of_nonneg_left hm (Real.exp_pos M).le
  rw [← mul_assoc, mul_comm (Real.sqrt d), ← mul_assoc, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul] at he
  have hrr : r ≤ Real.sqrt d * Real.exp M / 2 := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hd)
    rw [← mul_div_assoc, ← mul_assoc, Real.mul_self_sqrt hd.le]
    linarith only [he]
  linarith only [hrr, hb, hr]

/-- The approximation to 2b/3 forces the desired interval for the
logarithm of the modulus of u=z/b. Here z denotes |z|. -/
theorem in_box {b z t : ℝ} (hb : 0 < b)
    (h : |Real.exp t * z - 2*b/3| ≤ b/8) :
    t < -Real.log (z/b) ∧ -Real.log (z/b) ≤ t+1 := by
  have hl : 1/2 < Real.exp t * (z/b) := by
    rw [← mul_div_assoc, lt_div_iff₀ hb]
    linarith [(abs_le.mp h).1]
  have hu : Real.exp t * (z/b) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ hb]
    linarith [(abs_le.mp h).2]
  have hz : 0 < z/b := pos_of_mul_pos_right (by linarith : 0 < Real.exp t * (z/b))
    (Real.exp_pos t).le
  have hlo := Real.log_lt_log (by norm_num : (0 : ℝ) < 1/2) hl
  have hhi := Real.log_lt_log (by positivity) hu
  rw [Real.log_mul (Real.exp_pos t).ne' hz.ne', Real.log_exp, Real.log_one] at hhi
  rw [Real.log_mul (Real.exp_pos t).ne' hz.ne', Real.log_exp, one_div, Real.log_inv] at hlo
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- A prime bounded by C(1+log N I) contributes only logarithmically
in the degree. A is the normalized logarithm of the ideal norm. -/
theorem log_prime_bound {C p d A : ℝ} (hd : 1 ≤ d) (ha : 0 ≤ A)
    (hc : 1 ≤ C) (hp : 0 < p) (h : p ≤ C*(1+d*A)) :
    Real.log p ≤ Real.log C + Real.log d + A := by
  have hd' : 0 < d := by linarith
  have hc' : 0 < C := by linarith
  have ht : p ≤ C*d*(1+A) := by
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hc'.le)
  have hl := Real.log_le_log hp ht
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc'.ne' hd'.ne'] at hl
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+A by linarith)]

/-- Combine the bound on the denominator b with the contribution
of the auxiliary prime p. -/
theorem denominator_height {C p d A T δ b : ℝ} (hd : 1 ≤ d) (ha : 0 ≤ A)
    (ht : 0 ≤ T) (hδ : 0 ≤ δ) (hc : 1 ≤ C) (hp : 0 < p) (hb : 0 < b)
    (h : p ≤ C*(1+d*A)) (hsize : b ≤ 16 * Real.sqrt d * Real.exp (δ+A+T) * p) :
    Real.log b ≤ (16+C)*(1+Real.log d+δ+A+T) := by
  have hd' : 0 < d := by linarith
  have hl := Real.log_le_log hb hsize
  rw [Real.log_mul (by positivity) hp.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_sqrt hd'.le, Real.log_exp] at hl
  have hx := Real.log_nonneg hd
  have hu : 0 ≤ C*(Real.log d+δ+A+T) := by positivity
  linarith only [hl, hx, hu, ha, ht, hδ, log_prime_bound hd ha hc hp h,
    Real.log_le_sub_one_of_pos (show 0 < C by linarith),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]


namespace Places

variable {ι : Type*} [Fintype ι] (P : Places ι)

theorem A₀_nonneg (R : ℝ) : 0 ≤ P.A₀ R := by
  unfold A₀ mean
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (P.nonneg i)
  change 0 ≤ (P.v i).ideal R
  cases P.v i with
  | infinite _ _ _ _ _ _ => simp [Place.ideal]
  | finite σ m n hσ _ _ =>
    simp only [Place.ideal]
    split
    · rename_i hh
      have hp : 0 < (finiteOrder R (m*σ) σ n.toNat : ℝ) := by exact_mod_cast hh
      exact mul_nonneg (by linarith) hσ.le
    exact le_rfl

theorem T₀_nonneg {R : ℝ} (hr : 4 ≤ R) : 0 ≤ P.T₀ R :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg i) ((P.v i).target_bound hr).1

/-- A sufficient arithmetic approximation hypothesis. The finite
orders are those supplied by CRT. At infinity the closeness to 2b/3
is stated for the moduli, as follows by the reverse triangle inequality.
The role of d is the degree of the field. -/
structure Approximation {α : Type*} (hu : α → ℝ) (s : α → ι → ℝ)
    (R : ℕ) (C d δ : ℝ) where
  u : α
  p : ℝ
  b : ℝ
  hp : 0 < p
  hb : 0 < b
  prime_bound : p ≤ C*(1+d*P.A₀ R)
  size : b ≤ 16 * Real.sqrt d * Real.exp (δ+P.A₀ R+P.T₀ R) * p
  height : hu u ≤ Real.log b
  orders : ∀ i, (P.v i).arch = 0 → (P.v i).realizes R (s u i)
  box : ∀ i, (P.v i).arch = 1 → ∃ z : ℝ,
    s u i = -Real.log (z/b) ∧ |Real.exp ((P.v i).target R) * z - 2*b/3| ≤ b/8

/-- Final estimate with the exponent in §2. The inputs are restricted
to a candidate auxiliary number with the indicated size, orders and
approximation properties, and the arithmetic vanishing principle. -/
theorem asymmetric_of_approximation {α : Type*} (hu : α → ℝ) (s : α → ι → ℝ)
    {R : ℕ} {C d δ : ℝ} (hR : 4 ≤ R) (hc : 1 ≤ C) (hd : 1 ≤ d) (hδ : 0 ≤ δ)
    (a : P.Approximation hu s R C d δ)
    (vanish : ∀ u, P.Vanishing R ((R : ℝ)^(32^18 : ℕ)*((1+Real.log d)^(32^18 : ℕ)+δ))
      (hu u) (s u)) :
    P.E ≤ (40+18*(16+C))*(P.h/R + (R : ℝ)^3*P.ρ +
      (R : ℝ)^(32^18 : ℕ)*((1+Real.log d)^(32^18 : ℕ)+δ)) := by
  have hr : (4:ℝ) ≤ R := by exact_mod_cast hR
  apply P.asymmetric hu s hR (by decide : 3 ≤ (32^18 : ℕ)) (by linarith : 0 ≤ 16+C)
    (le_add_of_nonneg_right (Real.log_nonneg hd)) hδ _ vanish
  refine ⟨a.u, a.height.trans (denominator_height hd (P.A₀_nonneg R)
    (P.T₀_nonneg hr) hδ hc a.hp a.hb a.prime_bound a.size), ?_⟩
  intro i
  cases hi : P.v i with
  | finite σ m n hσ hy hu' =>
    simpa only [hi] using a.orders i (by rw [hi]; rfl)
  | infinite X Y hx hy hx' hy' =>
    obtain ⟨z, hs, hz⟩ := a.box i (by rw [hi]; rfl)
    rw [hs]
    rw [hi] at hz
    exact in_box a.hb hz

end Places
end Schinzel.Witt
