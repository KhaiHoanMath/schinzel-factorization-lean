module

public import Schinzel.GridSheetDegree

@[expose] public section

/-!
# Degree and exclusion of a small factor from sheet data

A single numerical error controls both frequency ranges. The small
denominators cost less than a further factor Q, already covered by
the Q² in the reciprocal window.
-/

noncomputable section
namespace Schinzel.Grid
open Finset Filter Asymptotics Real

variable {B Q n P : ℕ} [NeZero B] {I : Fin n → Finset (ZMod B)} {d E Δ : ℝ}

theorem SheetBounds.small_error (h : SheetBounds I Q d E Δ) (P : ℕ) (hQ : 0 < Q)
    {r : ℝ} (hr : 0 ≤ r) (hs : sheetBound n B Q P E Δ ≤ r * log Q) :
    (smallOrders Q).card * sheetError n B Q P E ≤ r := by
  have he := (show 0 ≤ discrepancy I d from sum_nonneg fun _ _ => abs_nonneg _).trans
    (h.counts.trans (h.error_le P))
  have hcard : ((smallOrders Q).card : ℝ) ≤ Q := by
    exact_mod_cast (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (smallOrders_card Q)
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hlog : log Q ≤ Q := (log_le_sub_one_of_pos hq).trans (by linarith)
  refine (mul_le_mul_of_nonneg_right hcard he).trans ?_
  apply le_of_mul_le_mul_right _ hq
  have hl := hs.trans (mul_le_mul_of_nonneg_left hlog hr)
  unfold sheetBound at hl
  linarith only [hl, h.nonneg]

variable [NeZero n]

/-- With small total error, the divisor occupies more than half the
degree of any polynomial of degree at most nB + L in this range. -/
theorem SheetBounds.excludes_smaller_factor (h : SheetBounds I Q d E Δ)
    (hQ : 0 < Q) (hB : 2*Q^3 ≤ B) (hp : 0 < P) (hP : 2*(3*P)*Q^2 ≤ B)
    (hlog : 16*log 4 ≤ log Q) (hd : 0 < d) {L : ℝ} (hL : 2*L ≤ (n:ℝ)*B)
    (hs : sheetBound n B Q P E Δ ≤ d*log Q / 350) :
    (n:ℝ)*B + L < 2*d := by
  exact (h.covers hB hp hP).excludes_smaller_factor hQ (by omega) hlog hd hL
    (h.small_error P hQ (by positivity) (by linarith only [hs])) hs

/-- The asymptotic degree estimate with a single little-o hypothesis
on the combined error term. -/
theorem degree_via_sheets {α : Type*} {f : Filter α} (n B Q P : α → ℕ)
    [∀ a, NeZero (n a)] [∀ a, NeZero (B a)]
    (I : ∀ a, Fin (n a) → Finset (ZMod (B a))) (d E Δ : α → ℝ)
    (hd : ∀ᶠ a in f, 0 < d a)
    (hQ : Tendsto Q f atTop)
    (hsize : ∀ᶠ a in f, 2*Q a^3 ≤ B a ∧ 0 < P a ∧ 2*(3*P a)*Q a^2 ≤ B a)
    (h : ∀ᶠ a in f, SheetBounds (I a) (Q a) (d a) (E a) (Δ a))
    (hs : (fun a => sheetBound (n a) (B a) (Q a) (P a) (E a) (Δ a)) =o[f]
      (fun a => d a * log (Q a))) :
    d ~[f] (fun a => (n a : ℝ) * B a) := by
  refine degree_via_covers n B Q I d
    (fun a => sheetError (n a) (B a) (Q a) (P a) (E a)) _ hd hQ ?_ ?_ ?_ hs
  · filter_upwards [hsize] with a ha
    omega
  · filter_upwards [hsize, h] with a ha he
    exact he.covers ha.1 ha.2.1 ha.2.2
  · refine IsLittleO.of_bound fun ε hε => ?_
    filter_upwards [hd, h, hQ.eventually (eventually_gt_atTop 0), hs.bound hε] with a ha he hq hl
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ Q a by exact_mod_cast hq)
    have hn := (show 0 ≤ discrepancy (I a) (d a) from sum_nonneg fun _ _ => abs_nonneg _).trans
      (he.counts.trans (he.error_le (P a)))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hn),
      Real.norm_eq_abs, abs_of_pos ha]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le hlog),
      ← mul_assoc] at hl
    exact he.small_error _ hq (by positivity) ((le_abs_self _).trans hl)

end Schinzel.Grid
