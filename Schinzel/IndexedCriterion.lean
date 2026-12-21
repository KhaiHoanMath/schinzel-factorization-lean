module

public import Schinzel.IndexedRows
public import Schinzel.GridScale
public import Schinzel.ReciprocalFactors

@[expose] public section

/-!
# A local irreducibility criterion on a stable line

The input is a *single* estimate for each cover order and each small
irreducible divisor. The grid, the minors, and the lower bounds on their
determinants are supplied to the estimate. In particular no choice of rows
is required from the caller.
-/

namespace Schinzel
open Polynomial NumberField Real Grid

variable {K : Type*} [Field K] [NumberField K]
  {F G : Polynomial (K[X])} {P H : K[X]} {B L n d Q : ℕ}
  {M C₀ : ℝ} {v : InfinitePlace K}

/-- The common error allowance for all the covers of one divisor.
The bounds on E and Δ use the choice of bandwidth in `GridScale`. -/
def IndexedDivisor.Estimates [NeZero B] (D : IndexedDivisor F G H B L n d M C₀ v)
    (Q : ℕ) : Prop :=
  ∃ E Δ : ℝ, 0 ≤ Δ ∧ (n:ℝ)*B ≤ (Q:ℝ)^35 * Δ ∧ (Q:ℝ)^2*E ≤ Δ ∧
    25550*Δ ≤ d*log Q ∧ ∀ q : ℕ, [NeZero q] → q ≤ Q → SheetEstimate D.row d E Δ q

theorem IndexedDivisor.majority [NeZero n] [NeZero B]
    (D : IndexedDivisor F G H B L n d M C₀ v)
    (hQ : 0 < Q) (hB : 6*Q^42 ≤ B) (hlog : 16*log 4 ≤ log Q)
    (hd : 0 < d) (hL : 2*L ≤ n*B) (h : D.Estimates Q) :
    n*B + L < 2*d := by
  obtain ⟨E, Δ, hΔ, hb, he, hu, hs⟩ := h
  have ht := (SheetBounds.of_completed hQ hΔ hs).excludes_half hQ hB hlog
    (by exact_mod_cast hd) (L := (L:ℝ)) (by exact_mod_cast hL) hb he hu
  exact_mod_cast ht

/-- The polynomial P may already have had its torsion factors removed.
Only small ordinary irreducible factors of P need to be tested. -/
theorem PlaneData.irreducible_of_estimates [NeZero B]
    (A : PlaneData F G P B L n d) (h0 : P.coeff 0 ≠ 0) (hd : 0 < d)
    (hs : StableAlong (bivariateLaurent F) ![(B : ℤ), 1])
    (hx : ¬ Polynomial.C X ∣ F) (v : InfinitePlace K)
    (hL : 0 < L) (hl : 2*L ≤ n*B) (hM : 12 ≤ M) (hB : (L:ℝ)*M^6 ≤ B)
    (hC : 0 ≤ C₀) (hh : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ C₀)
    (hQ : 0 < Q) (hb : 6*Q^42 ≤ B) (hlog : 16*log 4 ≤ log Q)
    (test : ∀ H : K[X], Irreducible H → H ∣ P → 2 * H.natDegree ≤ d →
      ∀ D : IndexedDivisor F G H B L n H.natDegree M C₀ v,
        (∀ q, 0 < q → q ≤ Q → D.LargeMinor (n*B) q) → D.Estimates Q) :
    Irreducible P.toLaurent := by
  let _ : NeZero n := ⟨A.pos.ne'⟩
  have hp : ¬ IsUnit P.toLaurent := by
    intro hu
    have hn := not_isUnit_of_natDegree_pos P (A.size.symm ▸ hd)
    exact hn (isUnit_iff_dvd_one.mpr ((RankOne.toLaurent_dvd_iff h0).mp hu.dvd))
  by_contra hbad
  obtain ⟨H, hi, he, hsmall⟩ := small_ordinary_factor h0 hp hbad
  rw [A.size] at hsmall
  have hz : H.coeff 0 ≠ 0 := by
    obtain ⟨g, rfl⟩ := he
    rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero] at h0
    exact left_ne_zero_of_mul h0
  have hu := (natDegree_le_of_dvd A.divisor A.ambient_degree.2).trans A.ambient_degree.1
  rw [A.size] at hu
  have A' : PlaneData F G H B L n H.natDegree :=
    ⟨A.constant, A.factor, A.ambient, A.degree, A.pos, A.bound, A.gap,
      he.trans A.divisor, rfl⟩
  obtain ⟨D, hD⟩ := A'.indexed_family hi.squarefree hz hi.natDegree_pos
    (show H.natDegree ≤ n*B by omega) v hx hL hM hB hC hh hQ
    (fun _ hq _ => (A.of_stable hs hq).cover)
  have hm := D.majority hQ hb hlog hi.natDegree_pos hl (test H hi he hsmall D hD)
  omega

end Schinzel
