module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite Fourier argument in Section 4

A label selects a subset of the grid of order `B`. Positive frequencies are
used as in the manuscript. The normalization is counting measure on both
sides, so Plancherel has a factor equal to the size of the grid.
-/

open Finset Filter Asymptotics
open scoped ComplexConjugate

noncomputable section

namespace Schinzel.Grid

variable {B n : ℕ} [NeZero B]

/-- The Fourier sum of weights on a subset of a cyclic grid. -/
def transform (s : Finset (ZMod B)) (w : ZMod B → ℂ) (l : ZMod B) : ℂ :=
  ∑ k ∈ s, w k * ZMod.stdAddChar (l * k)

/-- Orthogonality in the variable of summation, for composite moduli too. -/
theorem orthogonality (k j : ZMod B) :
    (∑ l : ZMod B, ZMod.stdAddChar (l * k) * conj (ZMod.stdAddChar (l * j))) =
      if k = j then (B : ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
    ← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar B)]
  simp [sub_eq_zero, ZMod.card]

/-- Plancherel with arbitrary amplitudes. This also applies to the transforms
of the completed sums over the sheet index, with modulus q. -/
theorem parseval (s : Finset (ZMod B)) (w : ZMod B → ℂ) :
    (∑ l : ZMod B, ‖transform s w l‖ ^ 2) = (B : ℝ) * ∑ k ∈ s, ‖w k‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj']
  calc
    _ = ∑ l : ZMod B, ∑ k ∈ s, ∑ j ∈ s, (w k * conj (w j)) *
        (ZMod.stdAddChar (l * k) * conj (ZMod.stdAddChar (l * j))) := by
      apply sum_congr rfl
      intro l _
      rw [transform, map_sum, sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [map_mul (starRingEnd ℂ)]
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [sum_comm]
      simp_rw [← mul_sum, orthogonality]
      simp [hk, mul_comm]

/-- The unweighted exponential sum of a row of the grid. -/
def coeff (s : Finset (ZMod B)) (l : ZMod B) : ℂ :=
  ∑ k ∈ s, ZMod.stdAddChar (l * k)

theorem coeff_zero (s : Finset (ZMod B)) : coeff s 0 = s.card := by
  simp [coeff, AddChar.map_zero_eq_one]

/-- The zero frequency accounts for exactly the square of the row size. -/
theorem row_energy (s : Finset (ZMod B)) :
    (∑ l ∈ univ.erase (0 : ZMod B), ‖coeff s l‖ ^ 2) =
      (s.card : ℝ) * (B - (s.card : ℝ)) := by
  have h : (∑ l : ZMod B, ‖coeff s l‖ ^ 2) = (B : ℝ) * s.card := by
    simpa [transform, coeff] using parseval s (fun _ ↦ 1)
  rw [sum_erase_eq_sub (mem_univ _), h, coeff_zero, Complex.norm_natCast]
  ring

/-- Total squared Fourier mass away from zero. -/
def energy (I : Fin n → Finset (ZMod B)) : ℝ :=
  ∑ i, ∑ l ∈ univ.erase (0 : ZMod B), ‖coeff (I i) l‖ ^ 2

theorem energy_eq (I : Fin n → Finset (ZMod B)) :
    energy I = ∑ i, ((I i).card : ℝ) * (B - ((I i).card : ℝ)) := by
  simp_rw [energy, row_energy]

/-- Deviation from the *target* row size. The actual total may be smaller
because some roots are omitted from the grid. -/
def discrepancy (I : Fin n → Finset (ZMod B)) (d : ℝ) : ℝ :=
  ∑ i, |((I i).card : ℝ) - d / n|

theorem row_le (s : Finset (ZMod B)) : (s.card : ℝ) ≤ B := by
  exact_mod_cast (show s.card ≤ B by simpa [ZMod.card] using card_le_univ s)

variable [NeZero n]

/-- The excess over the full grid is bounded by the discrepancy alone. -/
theorem excess_le (I : Fin n → Finset (ZMod B)) (d : ℝ) :
    d - (n : ℝ) * B ≤ discrepancy I d := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  calc
    _ = ∑ _i : Fin n, (d / n - (B : ℝ)) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
        mul_div_cancel₀ _ hn]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      exact le_trans (sub_le_sub_left (row_le (I i)) _) (by
        rw [abs_sub_comm]
        exact le_abs_self _)

/-- On [0,B], the function x ↦ x(B-x) is B-Lipschitz. -/
private theorem shape_le {x y r : ℝ} (hx : 0 ≤ x) (hx' : x ≤ r)
    (hy : 0 ≤ y) (hy' : y ≤ r) :
    y * (r - y) ≤ x * (r - x) + r * |x - y| := by
  have h : |x + y - r| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
  have hv := mul_le_mul_of_nonneg_right h (abs_nonneg (x - y))
  rw [← abs_mul] at hv
  linarith [le_trans (le_abs_self _) hv]

/-- Quantitative estimate for the deficit. If d exceeds the entire grid
then this inequality is automatic, so no assumption d ≤ nB is required. -/
theorem deficit_le (I : Fin n → Finset (ZMod B)) {d : ℝ} (hd : 0 ≤ d) :
    d * ((n : ℝ) * B - d) ≤ (n : ℝ) * (energy I + B * discrepancy I d) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hd' : d ≤ (n : ℝ) * B
  · have hy : d / n ≤ (B : ℝ) := (div_le_iff₀ hn).mpr (by rwa [mul_comm])
    have hsum : d * ((B : ℝ) - d / n) ≤ energy I + B * discrepancy I d := by
      rw [energy_eq, discrepancy, mul_sum, ← sum_add_distrib]
      calc
        _ = ∑ _i : Fin n, d / n * ((B : ℝ) - d / n) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_div_cancel₀ _ hn.ne']
        _ ≤ _ := sum_le_sum fun i _ ↦
          shape_le (by positivity) (row_le (I i)) (by positivity) hy
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsum hn.le)
    field_simp
  · have he : 0 ≤ energy I := by
      exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc : 0 ≤ discrepancy I d := by
      exact sum_nonneg fun _ _ ↦ abs_nonneg _
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr (le_of_not_ge hd')))
      (by positivity)

/-- The finite form of the last step of Theorem 4.1. The constants and
hypotheses also cover degrees slightly greater than nB. -/
theorem degree_bound (I : Fin n → Finset (ZMod B)) {d ε : ℝ} (hd : 0 < d)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 2)
    (hcount : discrepancy I d ≤ ε * d)
    (henergy : energy I ≤ ε * (d * B)) :
    |d - (n : ℝ) * B| ≤ 2 * ε * ((n : ℝ) * B) := by
  have he := (excess_le I d).trans hcount
  have hd' : d ≤ 2 * ((n : ℝ) * B) := by
    linarith [mul_le_mul_of_nonneg_right hsmall hd.le]
  have hb : 0 ≤ (B : ℝ) := by positivity
  have hn : 0 ≤ (n : ℝ) := by positivity
  have h := (deficit_le I hd.le).trans (mul_le_mul_of_nonneg_left
    (add_le_add henergy (mul_le_mul_of_nonneg_left hcount hb)) hn)
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hd
    linarith
  · linarith [mul_le_mul_of_nonneg_left hd' hε]

/-- The grid size, the number of labels and the selected subsets may all
vary independently. Small discrepancy and small nonzero Fourier mass give
asymptotic equivalence to the full degree. -/
theorem degree_equivalent {α : Type*} {f : Filter α} (n B : α → ℕ)
    [∀ a, NeZero (n a)] [∀ a, NeZero (B a)]
    (I : ∀ a, Fin (n a) → Finset (ZMod (B a))) (d : α → ℝ)
    (hd : ∀ᶠ a in f, 0 < d a)
    (hcount : (fun a ↦ discrepancy (I a) (d a)) =o[f] d)
    (henergy : (fun a ↦ energy (I a)) =o[f] (fun a ↦ d a * (B a : ℝ))) :
    d ~[f] (fun a ↦ (n a : ℝ) * B a) := by
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hd, hcount.bound hδ, henergy.bound hδ] with a ha hc he
  have hb : 0 ≤ (B a : ℝ) := by positivity
  have hn : 0 ≤ (n a : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha] at hc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le hb)] at he
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn hb)]
  apply (degree_bound (I a) ha hδ.le (min_le_right _ _)
    ((le_abs_self _).trans hc) ((le_abs_self _).trans he)).trans
  exact mul_le_mul_of_nonneg_right (by linarith [show δ ≤ ε / 2 from min_le_left _ _])
    (mul_nonneg hn hb)

end Schinzel.Grid
