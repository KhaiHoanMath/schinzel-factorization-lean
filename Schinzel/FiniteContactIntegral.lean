module

public import Schinzel.FiniteContactDisc

@[expose] public section

/-!
# Integral polynomials and detection of a low coefficient

The estimates here take place in the valuation ring without choosing
a uniformizer. They will be used for polynomial approximations to
the local implicit function.
-/

namespace Schinzel.FiniteContact

open Finset Polynomial
variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {P Q : K[X]} {k : ℕ} {A : ℝ}

/-- Coefficients in the closed unit ball. -/
def Bounded (v : AbsoluteValue K ℝ) (P : K[X]) : Prop := ∀ i, v (P.coeff i) ≤ 1

theorem Bounded.divX (h : Bounded v P) : Bounded v P.divX :=
  fun _ => by rw [coeff_divX]; exact h _

theorem bounded_zero (v : AbsoluteValue K ℝ) : Bounded v 0 :=
  fun _ => by simp

theorem bounded_one (v : AbsoluteValue K ℝ) : Bounded v 1 :=
  fun _ => by rw [coeff_one]; split <;> simp

include hv

theorem Bounded.sub (hp : Bounded v P) (hq : Bounded v Q) : Bounded v (P-Q) := by
  intro i
  rw [coeff_sub,sub_eq_add_neg]
  exact (hv _ _).trans (max_le (hp _) (by rw [v.map_neg];exact hq _))

theorem Bounded.mul (hp : Bounded v P) (hq : Bounded v Q) : Bounded v (P*Q) := by
  intro i
  rw [coeff_mul]
  apply bound_sum hv zero_le_one
  intro j _
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hp _)).trans (hq _)

theorem Bounded.pow (hp : Bounded v P) (n : ℕ) : Bounded v (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact bounded_one _
  | succ n ih => rw [pow_succ]; exact ih.mul hv hp

theorem Bounded.sum {ι : Type*} (S : Finset ι) {f : ι → K[X]}
    (h : ∀ i ∈ S, Bounded v (f i)) : Bounded v (∑ i ∈ S, f i) := by
  intro i
  rw [finsetSum_coeff]
  exact bound_sum hv zero_le_one fun j hj => h j hj i

theorem Bounded.eval_order (hp : Bounded v P) {x : K} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hx : v x ≤ ρ) {d : ℕ} (hd : X ^ d ∣ P) : v (P.eval x) ≤ ρ ^ d := by
  rw [eval_eq_sum_range]
  have hpos := (v.nonneg _).trans hx
  apply bound_sum hv (pow_nonneg hpos d)
  intro i _
  rcases lt_or_ge i d with hi|hi
  · rw [X_pow_dvd_iff.mp hd i hi,zero_mul,map_zero]
    exact pow_nonneg hpos d
  rw [map_mul,map_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (v.nonneg _) _) (hp _)).trans
    ((pow_le_pow_left₀ (v.nonneg _) hx _).trans (pow_le_pow_of_le_one hpos hρ hi))

theorem Bounded.eval (hp : Bounded v P) {x : K} (hx : v x ≤ 1) : v (P.eval x) ≤ 1 := by
  simpa using hp.eval_order hv le_rfl hx (show X ^ 0 ∣ P by simp)

/-- If a product has a large coefficient, the other factor being
bounded, the first factor already has a large low coefficient. -/
theorem large_factor (hq : Bounded v Q) (h : A ≤ v ((P*Q).coeff k)) :
    ∃ i ≤ k, A ≤ v (P.coeff i) := by
  rw [coeff_mul] at h
  obtain ⟨⟨i,j⟩,hij,hl⟩ := hv.finset_image_add_of_nonempty
    (fun q : ℕ × ℕ => P.coeff q.1 * Q.coeff q.2)
    (show (antidiagonal k).Nonempty from ⟨(k,0),mem_antidiagonal.mpr (by simp)⟩)
  have hij' : i+j=k := mem_antidiagonal.mp hij
  dsimp only at hl
  rw [map_mul] at hl
  exact ⟨i,by omega,(h.trans hl).trans (mul_le_of_le_one_right (v.nonneg _) (hq j))⟩

/-- A factor with unit constant coefficient preserves the first
coefficient reaching any prescribed threshold. -/
theorem large_times_unit (hq : Bounded v Q) (hu : v (Q.coeff 0) = 1)
    (h : A ≤ v (P.coeff k)) : ∃ i ≤ k, A ≤ v ((P*Q).coeff i) := by
  classical
  have h' : ∃ i, A ≤ v (P.coeff i) := ⟨k,h⟩
  let i := Nat.find h'
  have hi : A ≤ v (P.coeff i) := Nat.find_spec h'
  refine ⟨i,Nat.find_min' h' h,?_⟩
  have hm : (i,0) ∈ antidiagonal i := mem_antidiagonal.mpr (by simp)
  rw [coeff_mul,hv.apply_sum_eq_of_lt _ v.map_neg hm ?_]
  · simpa only [map_mul,hu,mul_one] using hi
  rintro ⟨l,m⟩ hlm hne
  have hh : l + m = i := mem_antidiagonal.mp hlm
  have hl : l < i := by
    by_contra! he
    exact hne (Prod.ext (by dsimp;omega) (by dsimp;omega))
  dsimp only
  rw [map_mul,map_mul,hu,mul_one]
  exact (mul_le_of_le_one_right (v.nonneg _) (hq m)).trans_lt
    ((lt_of_not_ge (Nat.find_min h' hl)).trans_le hi)

omit hv in
/-- Differentiation multiplies the chosen coefficient by its order. -/
theorem derivative_large (hk : 0 < k) (h : A ≤ v (P.coeff k)) :
    A * v (k:K) ≤ v (P.derivative.coeff (k-1)) := by
  rw [coeff_derivative,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hk,map_mul]
  exact mul_le_mul_of_nonneg_right h (v.nonneg _)

theorem factorial_bound {i : ℕ} (hi : 0 < i) (hle : i ≤ k) :
    v (k.factorial:K) ≤ v (i:K) := by
  obtain ⟨a,ha⟩ := Nat.dvd_factorial hi hle
  rw [ha,Nat.cast_mul,map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (FiniteJet.integral_nat hv _)

end Schinzel.FiniteContact
