module

public import Schinzel.ArchLocalSum

@[expose] public section

/-!
# Lifting critical points

Write nᵢ for the integer exponents of the specialization and mᵢ for
the exponents in a transverse direction. The two coordinates of a
lift are T = α exp(z/N + d w) and S = exp(ℓ w). All identities here
apply to negative exponents as well.
-/

namespace Schinzel.Arch
open Finset

variable {ι : Type*}

noncomputable def terms (n : ι → ℤ) (c : ι → ℂ) (x : ℂ) (i : ι) : ℂ :=
  c i * x ^ n i

noncomputable def freq (n : ι → ℤ) (N : ℝ) (i : ι) : ℂ :=
  (n i:ℂ) / N

structure Chart (ι : Type*) where
  m : ι → ℤ
  d : ℂ
  ℓ : ℂ

noncomputable def Chart.trans (q : Chart ι) (n : ι → ℤ) (i : ι) : ℂ :=
  n i * q.d + q.m i * q.ℓ

structure Mark (ι : Type*) where
  chart : Chart ι
  T : ℂ
  S : ℂ

noncomputable def Chart.lift (q : Chart ι) (N : ℝ) (α z w : ℂ) : Mark ι :=
  ⟨q,α * Complex.exp (z/N + q.d*w),Complex.exp (q.ℓ*w)⟩

noncomputable def Mark.coeff (R : Mark ι) (n : ι → ℤ) (c : ι → ℂ) (i : ι) : ℂ :=
  terms n c R.T i * R.S ^ R.chart.m i

noncomputable def Mark.transverse (R : Mark ι) (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) : ℂ :=
  ∑ i ∈ s, R.coeff n c i * R.chart.m i

def Mark.Critical (R : Mark ι) (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) : Prop :=
  R.T ≠ 0 ∧ R.S ≠ 0 ∧ (∑ i ∈ s, R.coeff n c i) = 0 ∧
    (∑ i ∈ s, R.coeff n c i * n i) = 0 ∧ R.transverse s n c ≠ 0

theorem terms_exp (n : ι → ℤ) (c : ι → ℂ) (x z : ℂ) (i : ι) :
    terms n c (x*Complex.exp z) i = terms n c x i * Complex.exp (n i*z) := by
  rw [terms,terms,mul_zpow,Complex.exp_int_mul,mul_assoc]

theorem lift_recover (q : Chart ι) (N : ℝ) (α z w : ℂ) :
    α = (q.lift N α z w).T * Complex.exp (-(z/N + q.d*w)) := by
  simp only [Chart.lift,mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

theorem lift_coeff (q : Chart ι) (N : ℝ) (α z w : ℂ) (n : ι → ℤ) (c : ι → ℂ) (i : ι) :
    (q.lift N α z w).coeff n c i =
      terms n c α i * Complex.exp (freq n N i * z + q.trans n i * w) := by
  simp only [Mark.coeff,Chart.lift,terms_exp,← Complex.exp_int_mul,mul_assoc,← Complex.exp_add]
  congr 2
  rw [freq,Chart.trans]
  ring

theorem lift_sum (s : Finset ι) (q : Chart ι) (N : ℝ) (α z w : ℂ)
    (n : ι → ℤ) (c a : ι → ℂ) :
    bidiscSum s (freq n N) (q.trans n) (terms n c α * a) z w =
      ∑ i ∈ s, (q.lift N α z w).coeff n c i * a i := by
  apply sum_congr rfl
  intro i _
  rw [lift_coeff,Pi.mul_apply]
  ring

variable {s : Finset ι} {q : Chart ι} {N : ℝ} {α z w : ℂ} {n : ι → ℤ} {c : ι → ℂ}

theorem lift_critical (hN : 0 < N) (hα : α ≠ 0)
    (hf : bidiscSum s (freq n N) (q.trans n) (terms n c α) z w = 0)
    (hx : bidiscSum s (freq n N) (q.trans n) (terms n c α * freq n N) z w = 0)
    (hy : bidiscSum s (freq n N) (q.trans n) (terms n c α * q.trans n) z w ≠ 0) :
    (q.lift N α z w).Critical s n c ∧
    bidiscSum s (freq n N) (q.trans n) (terms n c α * q.trans n) z w =
      (q.lift N α z w).transverse s n c * q.ℓ := by
  let R := q.lift N α z w
  have h0 : (∑ i ∈ s, R.coeff n c i) = 0 := by
    simpa only [R,lift_coeff,bidiscSum] using hf
  have hx' : (∑ i ∈ s, R.coeff n c i * n i) = 0 := by
    rw [lift_sum] at hx
    simp only [freq,← mul_div_assoc,← sum_div] at hx
    exact (div_eq_zero_iff.mp hx).resolve_right (Complex.ofReal_ne_zero.mpr hN.ne')
  have he : bidiscSum s (freq n N) (q.trans n) (terms n c α * q.trans n) z w =
      R.transverse s n c * q.ℓ := by
    rw [lift_sum]
    simp only [Chart.trans,mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
    rw [show (∑ i ∈ s, (q.lift N α z w).coeff n c i * n i) = 0 from hx',zero_mul,zero_add]
    rfl
  refine ⟨⟨mul_ne_zero hα (Complex.exp_ne_zero _),Complex.exp_ne_zero _,h0,hx',?_⟩,he⟩
  exact left_ne_zero_of_mul (he.symm.trans_ne hy)

end Schinzel.Arch
