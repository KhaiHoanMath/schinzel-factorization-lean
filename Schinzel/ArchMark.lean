module

public import Schinzel.ArchCount
public import Schinzel.ArchLinear
public import Schinzel.ArchGroup

@[expose] public section

/-!
# The exponential coordinate at a critical point

Use ζ with α = T exp ζ. The function in ζ is entire, including when
the line has negative exponents. Its first nonzero Taylor coefficient
is a divided moment. At S = 1 this is the quantity charged at the
multiple root. At S ≠ 1 the transverse estimate supplies the charge.
-/

namespace Schinzel.Arch
open Finset Real Metric

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {R : Mark ι} {H : ℝ} {ξ : ℂ}

namespace Mark

noncomputable def series (R : Mark ι) (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) :=
  exponentialSum s (fun i => (n i : ℂ)) (terms n c R.T)

noncomputable def order (R : Mark ι) (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) : ℕ :=
  sInf {j : ℕ | taylor (R.series s n c) j ≠ 0}

theorem series_eq (R : Mark ι) (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) (ζ : ℂ) :
    R.series s n c ζ = ∑ i ∈ s, terms n c (R.T*Complex.exp ζ) i := by
  simp only [series,exponentialSum,terms_exp]

theorem order_spec (hT : R.T ≠ 0) (hinj : Set.InjOn n s) (hne : ∃ i ∈ s, c i ≠ 0) :
    R.order s n c < s.card ∧ (∀ k < R.order s n c, taylor (R.series s n c) k = 0) ∧
      taylor (R.series s n c) (R.order s n c) ≠ 0 := by
  have hni : Set.InjOn (fun i => (n i:ℂ)) s :=
    fun _ hi _ hj h => hinj hi hj (Int.cast_injective (α := ℂ) h)
  obtain ⟨i,hi,hc⟩ := hne
  obtain ⟨j,hj,hp,_⟩ := max_moment_pos hni
    ⟨i,hi,show terms n c R.T i ≠ 0 from mul_ne_zero hc (zpow_ne_zero _ hT)⟩
  let U := {k : ℕ | taylor (R.series s n c) k ≠ 0}
  have hj' : j ∈ U := by
    change taylor _ j ≠ 0
    rw [taylor,series,exponentialSum_moment]
    exact div_ne_zero (norm_pos_iff.mp hp) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  refine ⟨(Nat.sInf_le hj').trans_lt hj,fun k hk => ?_,Nat.sInf_mem ⟨j,hj'⟩⟩
  by_contra h
  exact hk.not_ge (Nat.sInf_le (show k ∈ U from h))

noncomputable def mass (R : Mark ι) (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) : ℝ :=
  ∑ i ∈ s, ‖R.coeff n c i‖

theorem mass_nonneg (R : Mark ι) (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) :
    0 ≤ R.mass s n c := sum_nonneg fun _ _ => norm_nonneg _

noncomputable def valueLoss (R : Mark ι) (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) : ℝ :=
  if R.S = 1 then max 0 (-log ‖taylor (R.series s n c) (R.order s n c)‖)
  else log 2 + max 0 (-log ‖R.transverse s n c‖) + max 0 (-log ‖R.S-1‖)

noncomputable def cost (R : Mark ι) (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) (H : ℝ) : ℝ :=
  log (1 + R.mass s n c) + 2 + 2*s.card*H + R.valueLoss s n c

theorem cost_nonneg (R : Mark ι) (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) (hH : 0 ≤ H) :
    0 ≤ R.cost s n c H := by
  have hm : 0 ≤ log (1 + R.mass s n c) := log_nonneg (le_add_of_nonneg_right (mass_nonneg ..))
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold cost valueLoss
  split <;> positivity

theorem taylor_loss (hc : R.Critical s n c) (hinj : Set.InjOn n s)
    (hne : ∃ i ∈ s, c i ≠ 0)
    (hv : R.S ≠ 1 → ‖R.transverse s n c‖ * ‖R.S-1‖ / 2 ≤ ‖∑ i ∈ s, terms n c R.T i‖) :
    -log ‖taylor (R.series s n c) (R.order s n c)‖ ≤ R.valueLoss s n c := by
  unfold valueLoss
  split
  · exact le_max_right _ _
  next h =>
    have ha := norm_pos_iff.mpr hc.2.2.2.2
    have hs := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hv' := hv h
    have hp : 0 < ‖R.transverse s n c‖ * ‖R.S-1‖ / 2 := by positivity
    have h0 : taylor (R.series s n c) 0 = ∑ i ∈ s, terms n c R.T i := by simp [series]
    have horder : R.order s n c = 0 := by
      by_contra hne'
      rw [(order_spec hc.1 hinj hne).2.1 _ (Nat.pos_of_ne_zero hne')] at h0
      exact (norm_pos_iff.mp (hp.trans_le hv')) h0.symm
    have hh := log_le_log hp hv'
    rw [log_div (by positivity) (by norm_num),log_mul ha.ne' hs.ne'] at hh
    rw [horder,h0]
    linarith only [hh,le_max_right (0:ℝ) (-log ‖R.transverse s n c‖),
      le_max_right (0:ℝ) (-log ‖R.S-1‖)]

end Mark
end Schinzel.Arch
