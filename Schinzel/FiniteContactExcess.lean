module

public import Schinzel.FiniteContactConclusion
public import Schinzel.WittOtherContacts
public import Schinzel.RamHeightTorus

@[expose] public section

/-!
# The remaining cost in the residue field of a critical point

At a prime of exact order one, the exclusion of a simple contact forces
ramification or failure of one of four unit tests. We pay for the former
with the different, and for the latter with ordinary heights. In the
test for the first coordinate, use a monomial of the original support:
its height is controlled even when the height of the coordinate is large.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Finset NumberField Real Schinzel.Witt Schinzel.Witt.ArithmeticPlaces
open scoped Classical

variable {K ι : Type} [Field K] [NumberField K]
  {s : Finset ι} {a b : ι → ℤ} {c : ι → K} {t u : K} {j : ℕ}

omit [NumberField K] in
theorem Assigned.asCentre {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {x : K} (h : Assigned v s a b c x t u) : Critical.Centre s a b c t u := by
  refine ⟨h.centre,?_,h.curve,h.critical,h.smooth⟩
  intro he
  have := unit_of_near hv h.near
  simp [he] at this

theorem prime_below (w : FinitePlace K) : ∃ p : ℕ, p.Prime ∧ w (p:K) < 1 := by
  let R := 𝓞 K ⧸ w.maximalIdeal.asIdeal
  let p := ringChar R
  refine ⟨p,CharP.char_is_prime R p,?_⟩
  have h : (p:𝓞 K) ∈ w.maximalIdeal.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast]
    exact CharP.cast_eq_zero R p
  have hn := (FinitePlace.norm_lt_one_iff_mem K w.maximalIdeal _).mpr h
  rw [map_natCast,FinitePlace.norm_embedding_eq] at hn
  exact hn

def penalty (w : FinitePlace K) (x : K) := loss w.val x + loss w.val x⁻¹

theorem penalty_nonneg (w : FinitePlace K) (x : K) : 0 ≤ penalty w x :=
  add_nonneg (loss_nonneg ..) (loss_nonneg ..)

theorem step_le_penalty (w : FinitePlace K) {x : K} (hx : x ≠ 0) (hne : w x ≠ 1) :
    primeStep w ≤ penalty w x := by
  have hz : primeOrder w x ≠ 0 := by
    intro he
    apply hne
    apply log_injOn_pos (show w x ∈ Set.Ioi (0:ℝ) from w.val.pos hx) (show (1:ℝ) ∈ Set.Ioi 0 from (zero_lt_one : (0:ℝ)<1))
    simpa [he] using primeOrder_log w hx
  rw [penalty,loss,loss,map_inv₀,log_inv,neg_neg,← FinitePlace.coe_apply]
  have h := primeOrder_log w hx
  rcases lt_or_gt_of_ne hz with he|he
  · have hn : (primeOrder w x : ℝ) ≤ -1 := by exact_mod_cast (show primeOrder w x ≤ -1 by omega)
    exact le_add_of_nonneg_of_le (le_max_left ..) ((show primeStep w ≤ log (w x) from by
      linarith only [h,mul_le_mul_of_nonneg_right hn (primeStep_pos w).le]).trans (le_max_right ..))
  · have hn : (1:ℝ) ≤ primeOrder w x := by exact_mod_cast (show 1 ≤ primeOrder w x by omega)
    exact le_add_of_le_of_nonneg ((show primeStep w ≤ -log (w x) from by
      linarith only [h,mul_le_mul_of_nonneg_right hn (primeStep_pos w).le]).trans (le_max_right ..))
      (le_max_left ..)

theorem penalty_height (S : Finset (FinitePlace K)) (x : K) :
    (∑ w ∈ S, penalty w x) / degree K ≤ 2 * height x := by
  simp only [penalty,sum_add_distrib,add_div,two_mul]
  apply add_le_add (finite_log_le_height S x)
  exact (finite_log_le_height S x⁻¹).trans_eq (by rw [height,height,Height.logHeight₁_inv])

theorem witness_not_unit (w : FinitePlace K) {k l : ℤ} (hk : k ≠ 0)
    (ht : t ≠ 0) (hu : w u = 1) (hne : w t ≠ 1) : w (t^k * u^l) ≠ 1 := by
  intro he
  rw [FinitePlace.coe_apply,map_mul,map_zpow₀,map_zpow₀,← FinitePlace.coe_apply w u,hu,one_zpow,
    mul_one] at he
  have hl := congrArg Real.log he
  rw [Real.log_zpow,log_one] at hl
  have hzero := (mul_eq_zero.mp hl).resolve_left (Int.cast_ne_zero.mpr hk)
  exact hne (log_injOn_pos (show w t ∈ Set.Ioi (0:ℝ) from w.val.pos ht)
    (show (1:ℝ) ∈ Set.Ioi 0 from (zero_lt_one : (0:ℝ)<1)) (hzero.trans log_one.symm))

/-- A simple contact surviving in the residue field pays for itself
through one of the four unit failures or the local different. -/
theorem step_bad (w : FinitePlace K) (ht : t ≠ 0) (hu : w u = 1)
    {k l : ℤ} (hk : k ≠ 0) (m : ℕ) {A J : K} (ha : A ≠ 0) (hj : J ≠ 0)
    (ho : ∀ p : ℕ, p.Prime → m ≤ p → w (p:K) < 1 → w t = 1 →
      w J = 1 → w A = 1 → w (u-1) ≠ w (p:K))
    (hs : primeOrder w (u-1) = 1) :
    primeStep w ≤ penalty w (m.factorial:K) + penalty w (t^k * u^l) +
      penalty w A + penalty w J + (diffExp w:ℝ) * logNorm w := by
  have hf := penalty_nonneg w (m.factorial:K)
  have ht' := penalty_nonneg w (t^k * u^l)
  have ha' := penalty_nonneg w A
  have hj' := penalty_nonneg w J
  have hd' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (diffExp w)) (logNorm_pos w).le
  obtain ⟨p,hp,hp'⟩ := prime_below w
  by_cases hmp : m ≤ p
  · by_cases ht1 : w t = 1
    · by_cases ha1 : w A = 1
      · by_cases hj1 : w J = 1
        · have hg := ho p hp hmp hp' ht1 hj1 ha1
          have hpn := w.val.pos (Nat.cast_ne_zero.mpr hp.ne_zero)
          have hs' : u-1 ≠ 0 := by intro h; simp [h,primeOrder] at hs
          have hl := primeOrder_log w hs'
          rw [hs,Int.cast_one,one_mul] at hl
          have he : primeExp w p ≠ 1 := by
            intro h
            apply hg
            apply log_injOn_pos (show w (u-1) ∈ Set.Ioi (0:ℝ) from w.val.pos hs')
              (show w (p:K) ∈ Set.Ioi (0:ℝ) from hpn)
            have h' := log_prime w hp
            rw [h,Nat.cast_one,one_mul] at h'
            exact neg_injective (hl.trans h'.symm)
          have h0 : primeExp w p ≠ 0 := by
            intro h
            have h' := log_prime w hp
            rw [h,Nat.cast_zero,zero_mul] at h'
            exact (neg_pos.mpr (Real.log_neg hpn hp')).ne' h'
          have hd : (1:ℝ) ≤ diffExp w := by
            exact_mod_cast (show 1 ≤ diffExp w from le_trans (by omega) (primeExp_sub_one_le w hp))
          have hle := mul_le_mul_of_nonneg_right hd (logNorm_pos w).le
          rw [one_mul] at hle
          exact le_add_of_nonneg_of_le (by positivity) hle
        · linarith only [step_le_penalty w hj hj1,hf,ht',ha',hd']
      · linarith only [step_le_penalty w ha ha1,hf,ht',hj',hd']
    · have hu' : u ≠ 0 := by intro he; simp [he,FinitePlace.coe_apply] at hu
      have he := witness_not_unit (k := k) (l := l) w hk ht hu ht1
      have hy := step_le_penalty w (mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hu')) he
      linarith only [hy,hf,ha',hj',hd']
  · have he : w (m.factorial:K) ≠ 1 := by
      obtain ⟨n,hn⟩ := Nat.dvd_factorial hp.pos (le_of_not_ge hmp)
      rw [hn,Nat.cast_mul,FinitePlace.coe_apply,map_mul]
      exact ((mul_le_of_le_one_right (w.val.nonneg _) (FiniteJet.integral_nat w.add_le _)).trans_lt hp').ne
    have hy := step_le_penalty w (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne') he
    linarith only [hy,ht',ha',hj',hd']


/-- The critical-point cost, before the height estimates for the chart
and before applying the asymmetric inequality. -/
def centreBudget (s : Finset ι) (a b : ι → ℤ) (c : ι → K) (t u : K) (j : ℕ) : ℝ :=
  3 * (∑ z ∈ s, height (t ^ a z * u ^ b z)) +
    3 * height (transverse s a b c t u) +
    3 * height (FiniteJet.jet s a (weight a b c t u) j) +
    2 * height (s.card.factorial:K) + logRootDiscr K +
    2 * (height (u-1) - numeratorRadical (u-1))

end Schinzel.FiniteContact
