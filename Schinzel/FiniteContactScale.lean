module

public import Schinzel.FiniteContactExact

@[expose] public section

/-!
# The normalized implicit polynomial on the torus

Let the exponents have been shifted separately in both variables to
make them nonnegative. At a root, both Euler derivatives are unchanged
by the shift. Write A for the transverse derivative. Substitution
(Z,Y) = (A²X,AW), followed by division by A², gives an integral
polynomial with transverse derivative 1 at the origin.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Polynomial Finset FiniteJet

variable {K ι : Type*} [Field K]

def scaled (s : Finset ι) (d e : ι → ℕ) (w : ι → K) (A : K) : Polynomial K[X] :=
  ∑ i ∈ s, C (C ((A^2)⁻¹ * w i) * (1 + C (A^2) * X) ^ d i) *
    (1 + C (C A) * X) ^ e i

private theorem scaled_binomial {R : Type*} [CommRing R] (a : R) (n k : ℕ) :
    ((1 + C a * X) ^ n).coeff k = (n.choose k:R) * a^k := by
  have h : (1 + C a * X)^n = ((1+X)^n).comp (C a * X) := by
    rw [pow_comp,add_comp,one_comp,X_comp]
  rw [h,comp_C_mul_X_coeff,coeff_one_add_X_pow]

theorem coeff_scaled (s : Finset ι) (d e : ι → ℕ) (w : ι → K) (A : K) (k l : ℕ) :
    ((scaled s d e w A).coeff l).coeff k =
      ((A^2)⁻¹ * (A^2)^k * A^l) *
        ∑ i ∈ s, w i * ((d i).choose k:K) * ((e i).choose l:K) := by
  rw [scaled,finsetSum_coeff,finsetSum_coeff,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul,scaled_binomial,← C_pow,← C_eq_natCast,← map_mul,coeff_mul_C,
    coeff_C_mul,scaled_binomial]
  ring

theorem scaled_x (s : Finset ι) (d e : ι → ℕ) (w : ι → K)
    {A : K} (ha : A ≠ 0) {k : ℕ} (hk : 0 < k) :
    ((scaled s d e w A).coeff 0).coeff k =
      (A^2)^(k-1) * jet s (fun i => (d i:ℤ)) w k := by
  rw [coeff_scaled,show (A^2)^k = A^2*(A^2)^(k-1) from by
    conv => lhs; rw [← Nat.add_sub_of_le hk]
    rw [pow_add,pow_one]]
  simp only [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 ha),one_mul,pow_zero,mul_one,
    Nat.choose_zero_right,Nat.cast_one,jet,Ring.choose_natCast,Int.cast_natCast]

theorem scaled_dx (s : Finset ι) (d e : ι → ℕ) (w : ι → K) {A : K} (ha : A ≠ 0) :
    ((dx (scaled s d e w A)).coeff 0).coeff 0 = ∑ i ∈ s, w i * (d i:K) := by
  rw [dx_coeff,coeff_derivative,zero_add,scaled_x s d e w ha one_pos,jet_one]
  simp

variable {s : Finset ι} {d e : ι → ℕ} {w : ι → K} {A : K}
  {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
include hv

theorem bounded_slope (hw : ∀ i ∈ s, v (w i) ≤ 1) (e : ι → ℕ) :
    v (∑ i ∈ s, w i * (e i:K)) ≤ 1 := by
  apply bound_sum hv zero_le_one
  intro i hi
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) (integral_nat hv _)).trans (hw i hi)

theorem normal_scaled (d : ι → ℕ) (hw : ∀ i ∈ s, v (w i) ≤ 1)
    (h0 : ∑ i ∈ s, w i = 0) (he : ∑ i ∈ s, w i * (e i:K) = A) (ha : A ≠ 0) :
    Normal v (scaled s d e w A) := by
  have hzero : ((scaled s d e w A).coeff 0).coeff 0 = 0 := by
    simp [coeff_scaled,h0]
  have hunit : ((scaled s d e w A).coeff 1).coeff 0 = 1 := by
    simp only [coeff_scaled,pow_zero,mul_one,pow_one,Nat.choose_zero_right,Nat.cast_one,
      Nat.choose_one_right,he,mul_assoc,← sq]
    exact inv_mul_cancel₀ (pow_ne_zero _ ha)
  refine ⟨?_,hzero,hunit⟩
  have hb : v A ≤ 1 := he ▸ bounded_slope hv hw e
  intro l k
  by_cases hl : 2*k+l < 2
  · have hk : k = 0 := by omega
    subst k
    rcases show l=0 ∨ l=1 by omega with rfl|rfl
    · rw [hzero,map_zero];exact zero_le_one
    · rw [hunit,map_one]
  have he' : (A^2)⁻¹ * (A^2)^k * A^l = A^(2*k+l-2) := by
    rw [mul_assoc,← pow_mul,← pow_add]
    rw [show A^(2*k+l) = A^2 * A^(2*k+l-2) from by rw [← pow_add,Nat.add_sub_of_le (by omega)],
      ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha),one_mul]
  rw [coeff_scaled,he',map_mul,map_pow]
  apply (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) hb)).trans
  apply bound_sum hv zero_le_one
  intro i hi
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.nonneg _) (integral_nat hv _)).trans ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) (integral_nat hv _)).trans (hw i hi)

end Schinzel.FiniteContact
