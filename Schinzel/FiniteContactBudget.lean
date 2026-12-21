module

public import Schinzel.FiniteContactAssignment

@[expose] public section

/-!
# A finite-place derivative estimate with one assignment

The local budget E bounds the proper subsums, the normalized
transverse slope, and the losses at the projected gcd and t factorial.
Then either the Euler derivative costs at most 3t E, or one critical
point suffices to cover the remaining cost.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Finset Real

variable {K ι : Type*} [Field K] [CharZero K] {s : Finset ι} {a b : ι → ℤ} {c : ι → K}
  {x r : K} {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {q k : ℕ} {E : ℝ}

private theorem jet_budget (hs : 0 < s.card) (hq : 0 < q)
    (hcost : -log (v (q:K)) ≤ E) {w : K} (hw : w ≠ 0) (h : -log (v w) ≤ E) :
    exp (-(s.card:ℝ)*E) ≤ v (q:K)^(s.card-1) * v w := by
  have hp := pow_pos (v.pos (Nat.cast_ne_zero.mpr hq.ne')) (s.card-1)
  rw [← Real.log_le_log_iff (exp_pos _) (mul_pos hp (v.pos hw)),log_exp,
    Real.log_mul hp.ne' (v.pos hw).ne',Real.log_pow]
  have hle := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) (s.card-1))
  rw [Nat.cast_sub hs,Nat.cast_one] at hle ⊢
  linarith

include hv

private theorem scaled_budget (hk : k < s.card) (hE : 0 ≤ E)
    {A : K} (ha : A ≠ 0) (hc : -log (v A) ≤ E) (hf : -log (v (s.card.factorial:K)) ≤ E) :
    -log ((v A ^ 2)^(k-1) * exp (-(s.card:ℝ)*E) * v (k.factorial:K)) ≤
      3 * s.card * E := by
  have hfac (m : ℕ) : 0 < v (m.factorial:K) := v.pos
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have hp := pow_pos (pow_pos (v.pos ha) 2) (k-1)
  have hle : v (s.card.factorial:K) ≤ v (k.factorial:K) := by
    obtain ⟨l,hl⟩ := Nat.factorial_dvd_factorial hk.le
    rw [hl,Nat.cast_mul,map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (FiniteJet.integral_nat hv _)
  rw [log_mul (mul_pos hp (exp_pos _)).ne' (hfac k).ne',log_mul hp.ne' (exp_pos _).ne',
    Real.log_pow,Real.log_pow,log_exp]
  have h1 := Real.log_le_log (hfac _) hle
  have h2 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (k-1))
  have h3 : ((k-1:ℕ):ℝ) + 1 ≤ s.card := by exact_mod_cast show k-1+1 ≤ s.card by omega
  have h4 := mul_le_mul_of_nonneg_right h3 hE
  norm_num
  linarith only [h1,h2,h4,hE,hf]
/-- A version of (mv:local) assigning at most one point. -/
theorem finite_local [IsAlgClosed K] (hx : x ≠ 0)
    (he : q = (s ×ˢ s).gcd (fun p => (a p.1 - a p.2).natAbs)) (hq : 0 < q)
    (hzero : ∑ i ∈ s, values a c x i = 0)
    (hproper : ∀ I : Finset ι, I.Nonempty → I ⊂ s → ∑ i ∈ I, values a c x i ≠ 0)
    (hr : r ≠ 0) (hw : ∀ i ∈ s, v (r * values a c x i) ≤ 1)
    (ha : response s a c x ≠ 0) (hb : slope s b (values a c x) ≠ 0)
    (hE : 0 ≤ E) (hsub : ∀ I : Finset ι, I.Nonempty → I ⊂ s →
      -log (v (∑ i ∈ I, values a c x i)) ≤ E)
    (hc : -log (v (r * slope s b (values a c x))) ≤ E)
    (hcost : -log (v (q:K)) ≤ E) (hf : -log (v (s.card.factorial:K)) ≤ E) :
    max 0 (-log (v (response s a c x))) ≤ 3 * s.card * E ∨
      ∃ t u : K, Assigned v s a b c x t u ∧
        max 0 (-log (v (response s a c x))) ≤
          3 * s.card * E + s.card * (-log (v (t/x-1))) := by
  have hs : 0 < s.card := by
    by_contra! h
    have h' := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [response,h'] at ha
  have hm (I : Finset ι) (hi : I.Nonempty) (hl : I ⊂ s) :=
    jet_budget hs hq hcost (hproper I hi hl) (hsub I hi hl)
  obtain ⟨k,hk,hk',hd⟩ := local_alternative hv he hq hzero hproper hr hw ha hb hm
  let D := (v (r * slope s b (values a c x))^2)^(k-1) * exp (-(s.card:ℝ)*E) *
    v (k.factorial:K)
  have hp : 0 < D := mul_pos
    (mul_pos (pow_pos (sq_pos_of_pos (v.pos (mul_ne_zero hr hb))) _) (exp_pos _))
    (v.pos (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'))
  have hbound : -log D ≤ 3 * s.card * E := scaled_budget hv hk' hE (mul_ne_zero hr hb) hc hf
  have hpos : 0 ≤ 3 * (s.card:ℝ) * E := by positivity
  rcases hd with hd|⟨ρ,z,u,hρ,hρ',heq,hp'⟩
  · left
    exact max_le hpos ((neg_le_neg (log_le_log hp hd)).trans hbound)
  · right
    obtain ⟨hass,hnear⟩ := assignment hv hx hr hw hzero ha hb hρ' hp'
    have hdn : 0 < v (x*z/x-1) := v.pos (sub_ne_zero.mpr fun e =>
      hass.distinct ((div_eq_one_iff_eq hx).mp e).symm)
    have hnonneg := neg_nonneg.mpr (Real.log_nonpos hdn.le (hnear.trans hρ'.le))
    refine ⟨x*z,u,hass,max_le (add_nonneg hpos (mul_nonneg (Nat.cast_nonneg _) hnonneg)) ?_⟩
    have hlog : log D + k * log ρ = log (v (response s a c x)) := by
      rw [← Real.log_pow,← Real.log_mul hp.ne' (pow_pos hρ k).ne']
      exact congrArg log heq
    have hmul := mul_le_mul (Nat.cast_le.mpr hk'.le) (neg_le_neg (Real.log_le_log hdn hnear))
      (neg_nonneg.mpr (Real.log_nonpos hρ.le hρ'.le)) (Nat.cast_nonneg _)
    linarith only [hlog,hmul,hbound]

end Schinzel.FiniteContact
