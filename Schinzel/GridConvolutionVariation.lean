module

public import Schinzel.GridConvolutionTaper
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Fourier tail from total variation

Use the shortest representative of each cyclic frequency. A finite
difference gives decay of order one in that representative, and the
reciprocal squares are summable with a bound independent of B.
-/

noncomputable section
namespace Schinzel.Grid
open Finset
open scoped Real

variable {B : ℕ} [NeZero B] {P : ℕ}

/-- Membership expressed in terms of the shortest representative. -/
theorem mem_freqBand_natAbs {l : ZMod B} :
    l ∈ freqBand B P ↔ l.valMinAbs.natAbs ≤ P := by
  constructor
  · intro hl
    by_cases hp : B / 2 ≤ P
    · exact l.natAbs_valMinAbs_le.trans hp
    obtain ⟨j, hj, hj', he⟩ := mem_freqBand_iff.mp hl
    have hv : l.valMinAbs = j := (l.valMinAbs_spec j).mpr ⟨he.symm, by
      rw [Set.mem_Ioc]
      omega⟩
    omega
  · intro h
    exact mem_freqBand_iff.mpr ⟨l.valMinAbs, by omega, by omega, l.coe_valMinAbs⟩

/-- The cyclic variation includes the jump across the cut. -/
def gridVariation (u : ZMod B → ℂ) : ℝ := ∑ k, ‖u (k + 1) - u k‖

theorem gridVariation_nonneg (u : ZMod B → ℂ) : 0 ≤ gridVariation u :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem character_chord (l : ZMod B) :
    4 * (l.valMinAbs.natAbs : ℝ) ≤ (B : ℝ) * ‖ZMod.stdAddChar l - 1‖ := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hd : (l.valMinAbs.natAbs : ℝ) * 2 ≤ B := by
    exact_mod_cast (Nat.le_div_two_iff_mul_two_le.mp l.natAbs_valMinAbs_le)
  let t : ℝ := π * l.valMinAbs / B
  have ht : |t| = π * l.valMinAbs.natAbs / B := by
    dsimp only [t]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hb,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hu : |t| ≤ π / 2 := by
    rw [ht, div_le_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left hd Real.pi_pos.le]
  have he : ZMod.stdAddChar l = Complex.exp (Complex.I * ((2 * t : ℝ) : ℂ)) := by
    have h := ZMod.stdAddChar_coe (N := B) l.valMinAbs
    rw [ZMod.coe_valMinAbs] at h
    rw [h]
    congr 1
    dsimp only [t]
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  calc
    _ = (B : ℝ) * (2 * (2 / π * |t|)) := by
      rw [ht]
      field_simp [Real.pi_pos.ne']
      ring
    _ ≤ _ := by
      gcongr
      exact Real.mul_abs_le_abs_sin hu

private theorem transform_difference (u : ZMod B → ℂ) (l : ZMod B) :
    transform univ (fun k => u (k+1) - u k) (-l) =
      (ZMod.stdAddChar l - 1) * transform univ u (-l) := by
  simp only [transform, sub_mul, one_mul, sum_sub_distrib, mul_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight 1)
  intro k
  rw [show Equiv.addRight 1 k = k + 1 from rfl, mul_left_comm, ← AddChar.map_add_eq_mul,
    show l + -l * (k + 1) = -l * k by ring]

theorem amplitude_decay (u : ZMod B → ℂ) (l : ZMod B) :
    4 * (l.valMinAbs.natAbs : ℝ) * ‖amplitude u l‖ ≤ gridVariation u := by
  have hb : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have he : transform univ u (-l) = amplitude u l * (B : ℂ) := by
    rw [amplitude, div_mul_cancel₀ _ hb]
  refine (mul_le_mul_of_nonneg_right (character_chord l) (norm_nonneg _)).trans ?_
  have hh : (B : ℝ) * ‖ZMod.stdAddChar l - 1‖ * ‖amplitude u l‖ =
      ‖transform univ (fun k => u (k+1) - u k) (-l)‖ := by
    rw [transform_difference, he, norm_mul, norm_mul, Complex.norm_natCast]
    ring
  rw [hh, transform, gridVariation]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro k _
  rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

private theorem inverse_sq_tail (hp : 0 < P) (b : ℕ) :
    (∑ d ∈ Ioc P b, (1 / (d : ℝ)) ^ 2) ≤ 1 / (P : ℝ) := by
  rcases le_total P b with h | h
  · suffices (∑ d ∈ Ioc P b, (1 / (d : ℝ)) ^ 2) ≤ 1 / (P : ℝ) - 1 / b from
      this.trans (sub_le_self _ (by positivity))
    induction b, h using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr (hp.trans_le hb)
      rw [sum_Ioc_succ_top hb, Nat.cast_succ]
      have hstep : (1 / ((b : ℝ) + 1)) ^ 2 ≤ 1 / b - 1 / (b + 1) := by
        field_simp
        linarith
      linarith
  · rw [Ioc_eq_empty_of_le h, sum_empty]
    positivity

omit [NeZero B] in
private theorem distance_fibre_card (S : Finset (ZMod B)) (d : ℕ) :
    (S.filter fun l => l.valMinAbs.natAbs = d).card ≤ 2 := by
  let T := S.filter fun l => l.valMinAbs.natAbs = d
  rcases T.eq_empty_or_nonempty with h | ⟨l, hl⟩
  · change T.card ≤ _
    rw [h, card_empty]
    omega
  have hs : T ⊆ {l, -l} := by
    intro m hm
    have he := (mem_filter.mp hm).2.trans (mem_filter.mp hl).2.symm
    simpa only [mem_insert, mem_singleton] using ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mp he
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

theorem amplitude_tail (u : ZMod B → ℂ) (hp : 0 < P) :
    (∑ l ∈ (freqBand B P)ᶜ, ‖amplitude u l‖ ^ 2) ≤ gridVariation u ^ 2 / (8 * P) := by
  have hmap (l : ZMod B) (hl : l ∈ (freqBand B P)ᶜ) :
      l.valMinAbs.natAbs ∈ Ioc P B := by
    refine mem_Ioc.mpr ⟨?_, l.natAbs_valMinAbs_le.trans (Nat.div_le_self ..)⟩
    exact lt_of_not_ge (fun hh => (mem_compl.mp hl) (mem_freqBand_natAbs.mpr hh))
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ d ∈ Ioc P B, (2 * (gridVariation u / 4) ^ 2) * (1 / (d : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro d hd
      have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (hp.trans (mem_Ioc.mp hd).1)
      let T := ((freqBand B P)ᶜ).filter fun l => l.valMinAbs.natAbs = d
      have hc : (T.card : ℝ) ≤ 2 := by exact_mod_cast distance_fibre_card (freqBand B P)ᶜ d
      have h (l : ZMod B) (hl : l ∈ T) :
          ‖amplitude u l‖ ^ 2 ≤ (gridVariation u / 4 * (1 / d)) ^ 2 := by
        have he := amplitude_decay u l
        rw [(mem_filter.mp hl).2] at he
        apply pow_le_pow_left₀ (norm_nonneg _)
        field_simp
        linarith
      refine (sum_le_card_nsmul T _ _ h).trans ?_
      rw [nsmul_eq_mul, mul_pow, mul_assoc (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (inverse_sq_tail hp B) (by positivity :
        0 ≤ 2 * (gridVariation u / 4) ^ 2)).trans_eq ?_
      ring

end Schinzel.Grid
