module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The local signs, rounding and averaging in §2.1

Write L = −log |x|, J = log⁺(1/|x−1|), s = −log |U| and
cost = νs = −log |λ|. At infinity the error unit is 1. At a
finite place it is zero for a unit x and σ otherwise. The excess E
is J at infinity and max (J−σ) 0 at a finite place.

The estimates below concern these real data. The simultaneous realization
of prescribed radii by a single algebraic number is a separate problem.
-/

namespace Schinzel.Witt

noncomputable section

/-- The exact signs in the two middle rows of the chart table. -/
def posCost (R s : ℝ) : ℝ := (-(R^2-1)*(2*R^2) + R^2) * s
def negCost (R s : ℝ) : ℝ := R^2 * (2*R^2+1) * s

/-- Numerical conditions on the four rows, retaining the information used
in the multiplier inequality. We allow zero radii-exponents, which have
the same cost as choosing row zero. -/
inductive Choice (R L E ε : ℝ) : ℝ → Prop where
  | pos (s : ℝ) (hl : 0 ≤ L) (hj : E ≤ 2 * ε)
      (hr : L ≤ 2 * R^2 * (s + ε)) : Choice R L E ε (posCost R s)
  | neg (s : ℝ) (hl : L ≤ 0) (hj : E ≤ 2 * ε)
      (hr : 2 * R^2 * s ≤ -L + 2 * R^2 * ε) : Choice R L E ε (negCost R s)
  | near (s : ℝ) (hl : L ≤ ε) (hj : E ≤ 2 * (s + ε)) :
      Choice R L E ε (-R * s)

theorem Choice.zero {R L E ε : ℝ} (hl : 0 ≤ L) (hu : L ≤ 2 * R^2 * ε)
    (hj : E ≤ 2 * ε) : Choice R L E ε 0 := by
  simpa [posCost] using Choice.pos (R := R) 0 hl hj (by simpa using hu)

section Bounds

variable {R L E ε cost : ℝ}

/-- Rewrite max(−L,0) + |L|/2 as 2 max(−L,0) + L/2. The coefficient
of L will disappear by the product formula. -/
theorem Choice.estimate (h : Choice R L E ε cost) (hR : 4 ≤ R) (he : 0 ≤ ε) :
    cost ≤ (3/2 - R^2)*L + 2 * max (-L) 0 - R/2 * E + 20*R^4 * ε := by
  have hr : 0 ≤ R := by linarith
  have hb : 16 ≤ R^2 := by nlinarith
  have hsq : R ≤ R^2 := by nlinarith
  have hfour : R^2 ≤ R^4 := by nlinarith [sq_nonneg (R^2-1)]
  have hd : 0 ≤ R^2 - 3/2 := by linarith
  cases h with
  | pos s hl hj hh =>
    rw [max_eq_right (neg_nonpos.mpr hl)]
    have hc : (R^2 - 3/2) * (2 * R^2) + R ≤ 20 * R^4 := by linarith
    unfold posCost
    linarith only [mul_le_mul_of_nonneg_left hh hd,
      mul_le_mul_of_nonneg_right hc he, mul_le_mul_of_nonneg_left hj hr]
  | neg s hl hj hh =>
    rw [max_eq_left (neg_nonneg.mpr hl)]
    have hc : (R^2 + 1/2) * (2 * R^2) + R ≤ 20 * R^4 := by linarith
    unfold negCost
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ R^2 + 1/2 by linarith),
      mul_le_mul_of_nonneg_right hc he, mul_le_mul_of_nonneg_left hj hr]
  | near s hl hj =>
    have hc : R^2 - 3/2 + R ≤ 20 * R^4 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hl hd, le_max_right (-L) (0 : ℝ),
      mul_le_mul_of_nonneg_right hc he, mul_le_mul_of_nonneg_left hj hr]

end Bounds


section Finite

variable {R L σ : ℝ}

/-- Prescribed order of u. The integer n is the nonnegative part of the
order of x−1. At L=0 the floor is a division of natural numbers. -/
def finiteOrder (R L σ : ℝ) (n : ℕ) : ℤ :=
  if 0 < L then ⌊L / (2 * R^2 * σ)⌋
  else if L < 0 then ⌈-L / (2 * R^2 * σ)⌉ else ↑(n / 2)

def finiteCost (R L σ : ℝ) (n : ℕ) : ℝ :=
  let s := (finiteOrder R L σ n : ℝ) * σ
  if 0 < L then posCost R s else if L < 0 then negCost R s else -R * s

theorem finiteOrder_nonneg (hR : 4 ≤ R) (hσ : 0 < σ) (L : ℝ) (n : ℕ) :
    0 ≤ finiteOrder R L σ n := by
  have h : 0 < 2 * R^2 * σ := by positivity
  unfold finiteOrder
  split
  · exact Int.floor_nonneg.mpr (div_nonneg (by linarith) h.le)
  split
  · exact Int.ceil_nonneg (div_nonneg (by linarith) h.le)
  exact Int.natCast_nonneg _

theorem finite_choice (hR : 4 ≤ R) (hσ : 0 < σ) (L : ℝ) (n : ℕ)
    (hunit : L ≠ 0 → n = 0) :
    Choice R L (max ((n : ℝ) * σ - σ) 0) (if L = 0 then 0 else σ) (finiteCost R L σ n) := by
  have hK : 0 < 2 * R^2 * σ := by positivity
  rcases lt_trichotomy 0 L with h|h|h
  · have hn := hunit (ne_of_gt h)
    simp only [finiteCost, finiteOrder, ite_eq_left h, ite_eq_right (ne_of_gt h), hn, Nat.cast_zero,
      zero_mul, zero_sub, max_eq_right (neg_nonpos.mpr hσ.le)]
    apply Choice.pos _ h.le (by linarith)
    have hh := (div_lt_iff₀ hK).mp (Int.lt_floor_add_one (L / (2 * R^2 * σ)))
    linarith only [hh]
  · subst L
    simp only [finiteCost, finiteOrder, lt_self_iff_false, ite_false, ite_true, Int.cast_natCast]
    apply Choice.near _ le_rfl
    apply max_le
    · have hh : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
      linarith only [mul_le_mul_of_nonneg_right hh hσ.le]
    · positivity
  · have hn := hunit (ne_of_lt h)
    simp only [finiteCost, finiteOrder, ite_eq_right (not_lt.mpr h.le), ite_eq_left h, ite_eq_right (ne_of_lt h),
      hn, Nat.cast_zero, zero_mul, zero_sub, max_eq_right (neg_nonpos.mpr hσ.le)]
    apply Choice.neg _ h.le (by linarith)
    have hh := Int.ceil_lt_add_one (-L / (2 * R^2 * σ))
    have hhh := (lt_div_iff₀ hK).mp (show (↑⌈-L / (2 * R^2 * σ)⌉ : ℝ) - 1 <
        -L / (2 * R^2 * σ) by linarith only [hh])
    linarith only [hhh]

end Finite


section Infinity

variable {R L J s : ℝ}

/-- The left endpoint in an archimedean component. -/
def archTarget (R L J : ℝ) : ℝ :=
  if 2 < J then J/2-1 else if 2*R^2 < L then L/(2*R^2)-1
  else if L < 0 then -L/(2*R^2) else 0

def archCost (R L J s : ℝ) : ℝ :=
  if 2 < J then -R*s else if 2*R^2 < L then posCost R s
  else if L < 0 then negCost R s else 0

/-- With X=|x| and Y=|x−1|, the reverse triangle inequality suffices. -/
theorem near_one {X Y : ℝ} (hx : 0 < X) (hy : 0 < Y) (hxy : 1 ≤ X+Y)
    (hj : 2 < max (-Real.log Y) 0) : -Real.log X ≤ 1 := by
  have hy' : 2 < -Real.log Y := by
    rcases lt_max_iff.mp hj with h|h
    · exact h
    · linarith
  have hy'' : Y < 1/2 := by
    rw [← Real.log_inv] at hy'
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
    have h' : (2 : ℝ) < Y⁻¹ := by linarith
    rw [← one_div, lt_div_iff₀ hy] at h'
    linarith
  have hx' : X⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ hx]; linarith
  rw [← Real.log_inv]
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hx)).trans (by linarith)

theorem arch_choice (hR : 4 ≤ R) (hnear : 2 < J → L ≤ 1)
    (hslo : archTarget R L J ≤ s) (hshi : s ≤ archTarget R L J + 1) :
    Choice R L J 1 (archCost R L J s) := by
  have hK : 0 < 2 * R^2 := by positivity
  unfold archTarget at hslo hshi
  unfold archCost
  split_ifs at * with h₁ h₂ h₃
  · exact Choice.near s (hnear h₁) (by linarith)
  · apply Choice.pos s (by linarith) (by linarith)
    rw [mul_comm]
    exact (div_le_iff₀ hK).mp (by linarith)
  · apply Choice.neg s (by linarith) (by linarith)
    have ht := (le_div_iff₀ hK).mp (show s - 1 ≤ -L/(2*R^2) by linarith)
    linarith only [ht]
  · exact Choice.zero (by linarith) (by linarith) (by linarith)

end Infinity

section Average

variable {ι : Type*} [Fintype ι]

/-- Weighted sum over any finite set of places containing the supports. -/
def mean (w f : ι → ℝ) := ∑ i, w i * f i

/-- Product formula cancellation in the multiplier mean. -/
theorem mean_lower {w L E ε cost : ι → ℝ} {h e ρ R : ℝ} (hR : 4 ≤ R)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ ε i)
    (hchoice : ∀ i, Choice R (L i) (E i) (ε i) (cost i))
    (hprod : mean w L = 0) (hh : mean w (fun i => max (-L i) 0) = h)
    (hex : mean w E = e) (hrad : mean w ε = 1+ρ) :
    R/2 * e - 2*h - 20*R^4*(1+ρ) ≤ -mean w cost := by
  have hm : mean w cost ≤ (3/2-R^2)*mean w L + 2*mean w (fun i => max (-L i) 0)
      - R/2*mean w E + 20*R^4*mean w ε := by
    unfold mean
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_left ((hchoice i).estimate hR (he i)) (hw i) using 1
    ring
  rw [hprod, hh, hex, hrad] at hm
  linarith

end Average

end
end Schinzel.Witt
