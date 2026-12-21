module

public import Schinzel.ArchLift
public import Schinzel.ArchPeriods
public import Schinzel.ArchCount

@[expose] public section

/-!
# Counting the roots assigned to one critical point

First count the possible logarithms w of the second coordinate.
With w fixed the inverse parametrization gives an exponential sum
in z. Distinct original roots must have distinct z-coordinates in
this fibre. In particular the estimate does not involve a spacing
bound for the original roots.
-/

namespace Schinzel.Arch
open Finset Real

variable {ι κ : Type*} {s : Finset ι} {u : Finset κ} {n : ι → ℤ} {c : ι → ℂ}
variable {N C D : ℝ} {x z w : κ → ℂ} {R : Mark ι}

noncomputable def zeroBound (t : ℕ) (C : ℝ) : ℝ :=
  (log (t.factorial:ℝ) + (2*C+2)*5) / log 2

theorem zeroBound_nonneg (t : ℕ) (hC : 0 ≤ C) : 0 ≤ zeroBound t C := by
  have h : 0 ≤ log (t.factorial:ℝ) := log_nonneg (by exact_mod_cast Nat.factorial_pos _)
  have hp : 0 < log 2 := log_pos (by norm_num)
  unfold zeroBound
  positivity

theorem coarse_fibre (hC : 0 ≤ C) (ha : ∀ i ∈ s, ‖freq n N i‖ ≤ C)
    (hinj : Set.InjOn (freq n N) s) (hne : ∃ i ∈ s, c i ≠ 0)
    (hx : Set.InjOn x u) {T : ℂ} (hT : T ≠ 0)
    (hz : ∀ k ∈ u, ‖z k‖ ≤ 1 ∧ x k = T * Complex.exp (-(z k)/N) ∧
      (∑ i ∈ s, terms n c (x k) i) = 0) :
    (u.card:ℝ) ≤ zeroBound s.card C := by
  rw [zeroBound,le_div_iff₀ (log_pos (by norm_num))]
  refine exponentialSum_zero_count (c := terms n c T) (p := fun k => -z k)
    hC ha hinj ?_ ?_ (fun k hk => ?_)
  · obtain ⟨i,hi,hc⟩ := hne
    exact ⟨i,hi,mul_ne_zero hc (zpow_ne_zero _ hT)⟩
  · intro i hi j hj he
    change -z i = -z j at he
    apply hx hi hj
    rw [(hz i hi).2.1,(hz j hj).2.1,he]
  · obtain ⟨hb,he,hf⟩ := hz k hk
    refine ⟨by simpa using hb,?_⟩
    rw [he] at hf
    refine Eq.trans (sum_congr rfl (fun i hi => ?_)) hf
    rw [terms_exp,freq]
    congr 2
    ring

/-- One coarse group contributes at most a constant times
1 + ‖ℓ‖ exp(-D), where exp(-D) bounds the logarithms w. -/
theorem coarse_group (hC : 0 ≤ C) (ha : ∀ i ∈ s, ‖freq n N i‖ ≤ C)
    (hinj : Set.InjOn (freq n N) s) (hne : ∃ i ∈ s, c i ≠ 0)
    (hx : Set.InjOn x u) (hT : R.T ≠ 0) (hb : R.chart.ℓ ≠ 0)
    (hz : ∀ k ∈ u, ‖z k‖ ≤ 1 ∧ ‖w k‖ ≤ exp (-D) ∧
      R.chart.lift N (x k) (z k) (w k) = R ∧ (∑ i ∈ s, terms n c (x k) i) = 0) :
    (u.card:ℝ) ≤ (2*(‖R.chart.ℓ‖*exp (-D))+1) * zeroBound s.card C := by
  classical
  have hw : ((u.image w).card:ℝ) ≤ 2*(‖R.chart.ℓ‖*exp (-D))+1 := by
    apply period_count (S := R.S) (by positivity) hb (Set.injOn_id _)
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    obtain ⟨_,hw,he,_⟩ := hz k hk
    change ‖R.chart.ℓ * w k‖ ≤ _ ∧ Complex.exp (R.chart.ℓ * w k) = R.S
    refine ⟨?_,?_⟩
    case refine_2 => exact congrArg Mark.S he
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (zeroBound_nonneg _ hC))
  rw [card_eq_sum_card_fiberwise (show Set.MapsTo w u (u.image w) from
    fun k hk => mem_image_of_mem w hk),Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun v hv => ?_
  let T := R.T * Complex.exp (-(R.chart.d*v))
  have hT' : T ≠ 0 := mul_ne_zero hT (Complex.exp_ne_zero _)
  refine coarse_fibre (z := z) hC ha hinj hne (hx.mono (filter_subset _ _)) hT'
    fun k hk => ?_
  obtain ⟨hk',hkv⟩ := mem_filter.mp hk
  obtain ⟨hzk,_,he,hf⟩ := hz k hk'
  refine ⟨hzk,?_,hf⟩
  have hh := lift_recover R.chart N (x k) (z k) (w k)
  rw [he,hkv] at hh
  refine hh.trans ?_
  unfold T
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

end Schinzel.Arch
