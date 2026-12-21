module

public import Schinzel.PlaneRange
public import Schinzel.IndexedOrderLog

@[expose] public section

/-!
# Degree comparison for a family of plane specializations

This is the asymptotic statement of §4. The number field is fixed. All
polynomials, the two widths, the order cutoff and the divisor may vary
along an arbitrary filter. The hypotheses contain no auxiliary error terms.
-/

namespace Schinzel
open Polynomial Filter Asymptotics Real

variable {K : Type*} [Field K] [NumberField K]

private theorem relative_loss {σ u r d N D h C : ℝ} {Q : ℕ}
    (hd : 0 < d) (hr : 0 < r) (hu : 0 < u) (hN : 0 < N)
    (hq : 2 ≤ (planeOrder σ N:ℝ)) (he : Q = planeOrder σ N)
    (hC : 4*r*C ≤ u*log Q) (hh : h ≤ C)
    (hD : (1 - (u*σ/4000)/r) * (d * log N) ≤ D) :
    r * (d * log N - D + 2*d*h) ≤ d * (u*log Q) := by
  subst Q
  have h := planeOrder_log hN hq
  have he : r * ((u*σ/4000)/r) = u*σ/4000 := by field_simp
  linarith only [mul_le_mul_of_nonneg_left hD hr.le,
    mul_le_mul_of_nonneg_left h (mul_pos hd hu).le,
    mul_le_mul_of_nonneg_left hC hd.le,
    mul_le_mul_of_nonneg_left hh (mul_pos hd hr).le,
    congrArg (fun x => x * (d * log N)) he]

variable {α : Type*} {l : Filter α} {σ : ℝ}

set_option exponentiation.threshold 1100 in
/-- In the notation of the paper, F is the chosen factor of G, n its
degree in the outer variable and N = n B. A lower bound of the form
D(H) ≥ (1-o(1)) d log N forces d ∼ N. -/
theorem plane_degree_equivalent (F G : α → Polynomial (K[X])) (H : α → K[X])
    (n B L d : α → ℕ) (hσ : 0 < σ)
    (hN : Tendsto (fun i => (n i:ℝ)*B i) l atTop)
    (hL : ∀ᶠ i in l, 0 < L i ∧ (L i:ℝ) ≤ B i * ((n i:ℝ)*B i)^(-σ))
    (hG : ∃ C : ℝ, ∀ᶠ i in l, planeCoefficientHeight (G i) ≤ C)
    (hplane : ∀ᶠ i in l, PlaneData (F i) (G i) (H i) (B i) (L i) (n i) (d i) ∧
      Squarefree (H i) ∧ (H i).coeff 0 ≠ 0 ∧ 0 < d i ∧ ¬ Polynomial.C X ∣ F i)
    (hc : ∀ᶠ i in l, ∀ q, 0 < q → q ≤ planeOrder σ ((n i:ℝ)*B i) →
      Irreducible (bivariateLaurent (coverPoly (B i%q) q (F i))))
    (hD : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l,
      (1 - δ) * (d i * log ((n i:ℝ)*B i)) ≤ discriminantHeight (H i)) :
    (fun i => (d i:ℝ)) ~[l] (fun i => (n i:ℝ)*B i) := by
  obtain ⟨C, hh⟩ := hG
  let r := (Module.finrank ℚ K : ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr Module.finrank_pos
  have hQ : Tendsto (fun i => planeOrder σ ((n i:ℝ)*B i)) l atTop :=
    (planeOrder_tendsto hσ).comp hN
  have hQ' : Tendsto (fun i => (planeOrder σ ((n i:ℝ)*B i):ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hQ
  have ht := Real.tendsto_log_atTop.comp hQ'
  refine IsLittleO.of_bound fun ε hε => ?_
  let t : ℝ := min (ε/70) 1
  let u : ℝ := t/(73*10^12)
  have hp : 0 < t := by unfold t; positivity
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := by
    unfold u
    linarith only [show t ≤ 1 from min_le_right _ _]
  filter_upwards [hplane, hc, hL, hh, hN.eventually (eventually_gt_atTop 0),
    hN.eventually (planeOrder_log_small hσ), hQ.eventually (eventually_ge_atTop 240),
    hQ'.eventually (eventually_ge_atTop (1/ε)), ht.eventually (eventually_ge_atTop (16*log 4)),
    ht.eventually (eventually_ge_atTop (1/u)), ht.eventually (eventually_ge_atTop (4*r*C/u)),
    hD (u*σ/4000/r) (by positivity)]
    with i hi hci hli hhi hn hv hq hq' hlog h₁ h₂ hdi
  obtain ⟨D, hs, h0, hd, hx⟩ := hi
  let N := (n i:ℝ)*B i
  let Q := planeOrder σ N
  change 1/u ≤ log Q at h₁
  change 4*r*C/u ≤ log Q at h₂
  change 16*log 4 ≤ log Q at hlog
  rw [← mul_assoc] at hv
  have R : PlaneRange (n i) (B i) (L i) Q :=
    ⟨hli.1, planeOrder_gap hn hli.2, hq, hlog, hv⟩
  have hqr : 2 ≤ (Q:ℝ) := by exact_mod_cast (show 2 ≤ Q from le_trans (by decide) hq)
  have hpos : 0 ≤ log Q := log_nonneg (by linarith)
  have hU : 1 ≤ u * log Q := by simpa [mul_comm] using (div_le_iff₀ hu).mp h₁
  have hC : 4*r*C ≤ u*log Q := by simpa [mul_comm] using (div_le_iff₀ hu).mp h₂
  have hheight : r * planeCoefficientHeight (G i) ≤ u*log Q := by
    linarith only [hC, hU, mul_le_mul_of_nonneg_left hhi hr.le]
  have hloss := relative_loss (Nat.cast_pos.mpr hd) hr hu hn hqr rfl hC hhi hdi
  have hlo := D.large_degree hs h0 hd hx hci R hU
    (mul_le_of_le_one_left hpos hu') hheight hloss hp.le
    (by unfold u; linarith : 73*10^12*(u*log Q) ≤ t*log Q)
  have hb := (natDegree_le_of_dvd D.divisor D.ambient_degree.2).trans D.ambient_degree.1
  rw [D.size] at hb
  have hupp : (d i:ℝ) ≤ (n i:ℝ)*B i + L i := by exact_mod_cast hb
  have hmul : (L i:ℝ)*Q ≤ (n i:ℝ)*B i := by
    exact_mod_cast ((Nat.mul_le_mul_left (L i) (Nat.le_self_pow (by decide : 1000 ≠ 0) Q)).trans
      R.gap).trans (Nat.le_mul_of_pos_left (B i) D.pos)
  have hll : (L i:ℝ) ≤ ε * ((n i:ℝ)*B i) := by
    have hq'' := (div_le_iff₀ hε).mp hq'
    change 1 ≤ (Q:ℝ) * ε at hq''
    linarith only [mul_le_mul_of_nonneg_left hq'' (Nat.cast_nonneg (α := ℝ) (L i)),
      mul_le_mul_of_nonneg_left hmul hε.le]
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn, abs_le]
  constructor
  · linarith only [hlo, mul_le_mul_of_nonneg_right
      (show t ≤ ε/70 from min_le_left _ _) hn.le]
  · linarith only [hupp, hll]

end Schinzel
