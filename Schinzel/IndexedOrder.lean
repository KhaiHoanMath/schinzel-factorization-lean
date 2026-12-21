module

public import Schinzel.IndexedPowers
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# The order cutoff in terms of the degree

For N = nB, choose Q = ⌊N^(σ/1000)⌋. The bound on L/B supplies all
the power savings in the analytic construction. The elementary floor
estimates also compare log Q to log N.
-/

namespace Schinzel
open Real Filter

noncomputable def planeOrder (σ N : ℝ) := ⌊N^(σ/1000)⌋₊

variable {σ N : ℝ} {n B L : ℕ}

theorem planeOrder_tendsto (hσ : 0 < σ) :
    Tendsto (planeOrder σ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (show 0 < σ/1000 by positivity))

set_option exponentiation.threshold 1100 in
theorem planeOrder_gap (hN : 0 < N) (hL : (L:ℝ) ≤ B * N^(-σ)) :
    L * (planeOrder σ N)^1000 ≤ B := by
  have hq : (planeOrder σ N:ℝ) ≤ N^(σ/1000) := Nat.floor_le (by positivity)
  rw [rpow_neg hN.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hL
  have hq' : (planeOrder σ N:ℝ)^1000 ≤ N^σ := by
    refine (pow_le_pow_left₀ (by positivity) hq 1000).trans_eq ?_
    rw [← rpow_mul_natCast hN.le]
    norm_num
  have h := (mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg L)).trans hL
  exact_mod_cast h

theorem planeOrder_log (hN : 0 < N) (hq : 2 ≤ (planeOrder σ N:ℝ)) :
    σ/1000 * log N ≤ 2 * log (planeOrder σ N) := by
  have h : N^(σ/1000) < (planeOrder σ N:ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : 0 < (planeOrder σ N:ℝ) := by linarith
  have hh := log_le_log (by positivity : 0 < N^(σ/1000))
    (by linarith only [h,hq] : N^(σ/1000) ≤ 2*planeOrder σ N)
  rw [log_rpow hN, log_mul (by norm_num) hp.ne'] at hh
  linarith only [hh, log_le_log (by norm_num) hq]

theorem planeOrder_volume (hσ : 0 < σ) (hN : 0 < N) (hq : 2 ≤ (planeOrder σ N:ℝ))
    (hbig : 4000/σ ≤ planeOrder σ N) : log N ≤ (planeOrder σ N:ℝ)^60/2 := by
  have h₁ := planeOrder_log hN hq
  have h₂ := log_le_self (Nat.cast_nonneg (α := ℝ) (planeOrder σ N))
  have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hσ).mp hbig)
    (Nat.cast_nonneg (α := ℝ) (planeOrder σ N))
  refine le_trans (b := (planeOrder σ N:ℝ)^2/2) ?_ ?_
  · apply le_of_mul_le_mul_left _ hσ
    linarith only [h₁, h₂, h₃]
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by decide)) (by norm_num)

/-- With L ≤ B N^(-σ) and N tending to infinity, the explicit
parameters satisfy every condition of the plane scale. -/
theorem PlaneScale.eventually_of_order {α : Type*} {l : Filter α}
    (n B L : α → ℕ) (hσ : 0 < σ)
    (hN : Tendsto (fun i => (n i:ℝ)*B i) l atTop)
    (hL : ∀ᶠ i in l, 0 < L i ∧ (L i:ℝ) ≤ B i * ((n i:ℝ)*B i)^(-σ)) :
    ∀ᶠ i in l,
      let Q := planeOrder σ ((n i:ℝ)*B i)
      PlaneScale (n i) (B i) (L i) Q (L i*Q^300) ((Q:ℝ)^40) ((Q:ℝ)^60) ((Q:ℝ)^60/2) := by
  have hQ : Tendsto (fun i => planeOrder σ ((n i:ℝ)*B i)) l atTop :=
    (planeOrder_tendsto hσ).comp hN
  have hQ' : Tendsto (fun i => (planeOrder σ ((n i:ℝ)*B i):ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hQ
  filter_upwards [hL, hN.eventually (eventually_gt_atTop 0), hQ.eventually (eventually_ge_atTop 240),
    hQ'.eventually (eventually_ge_atTop 2), hQ'.eventually (eventually_ge_atTop (4000/σ)),
    (Real.tendsto_log_atTop.comp hQ').eventually (eventually_ge_atTop (16*log 4))]
    with i hi hpos hq hq₂ hbig hlog
  have hn : 0 < n i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at hpos
    exact hpos.false
  exact PlaneScale.of_powers hn hi.1 (planeOrder_gap hpos hi.2) hq hlog
    (planeOrder_volume hσ hpos hq₂ hbig)

end Schinzel
