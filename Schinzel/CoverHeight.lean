module

public import Schinzel.CoverSpecialize
public import Schinzel.DiscriminantHeight
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Coefficient height on the power line

When the degree in x is smaller than B, distinct terms retain distinct
exponents upon setting y = x^B. The sum norm at an infinite place and
the Gauss norm at a finite place are then unchanged.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField Real
variable {K : Type*} [Field K] {P : Polynomial (K[X])} {B L : ℕ}

theorem planeSpecialize_coeff_mod (hB : L < B) (hP : ∀ i, (P.coeff i).natDegree ≤ L)
    (m : ℕ) :
    (planeSpecialize B P).coeff m = (P.coeff (m / B)).coeff (m % B) := by
  have h := planeSpecialize_coeff hB hP (m / B) (m % B) (Nat.mod_lt _ (Nat.zero_lt_of_lt hB))
  rwa [Nat.mod_add_div] at h

/-- Each nonzero coefficient appears exactly once, counted with its
index, even when coefficients at different indices have the same value. -/
theorem planeSpecialize_coeff_sum {M : Type*} [AddCommMonoid M]
    (hB : L < B) (hP : ∀ i, (P.coeff i).natDegree ≤ L) (w : K → M) :
    (∑ i ∈ (planeSpecialize B P).support, w ((planeSpecialize B P).coeff i)) =
      ∑ j ∈ P.support, ∑ r ∈ (P.coeff j).support, w ((P.coeff j).coeff r) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun i _ => ⟨i / B, i % B⟩) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_support_iff, planeSpecialize_coeff_mod hB hP] at hi
    refine Finset.mem_sigma.mpr ⟨mem_support_iff.mpr ?_, mem_support_iff.mpr hi⟩
    intro he
    exact hi (by rw [he, coeff_zero])
  · intro i _ j _ he
    have hh := congrArg (fun p : Σ _ : ℕ, ℕ => p.2 + B * p.1) he
    simpa only [Nat.mod_add_div] using hh
  · rintro ⟨j,r⟩ hj
    have hs : r ∈ (P.coeff j).support := (Finset.mem_sigma.mp hj).2
    have hr := (le_natDegree_of_mem_supp _ hs).trans_lt ((hP _).trans_lt hB)
    refine ⟨r + B*j, ?_, ?_⟩
    · rw [mem_support_iff, planeSpecialize_coeff hB hP _ _ hr]
      exact mem_support_iff.mp hs
    · rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hB), Nat.div_eq_of_lt hr, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · intro i _
    rw [planeSpecialize_coeff_mod hB hP]

variable [NumberField K]

/-- The finite-place maximum, first over x-coefficients and then over
the powers of y. -/
def planeGauss (v : FinitePlace K) (P : Polynomial (K[X])) : ℝ :=
  if h : P.support.Nonempty then P.support.sup' h (fun i => gauss v (P.coeff i)) else 0

theorem gauss_planeSpecialize (v : FinitePlace K) (hB : L < B)
    (hP : ∀ i, (P.coeff i).natDegree ≤ L) :
    gauss v (planeSpecialize B P) = planeGauss v P := by
  by_cases hp : P = 0
  · simp [hp, planeSpecialize, planeGauss]
  rw [planeGauss, dite_eq_left (support_nonempty.mpr hp)]
  apply le_antisymm
  · apply gauss_le_of_forall
    intro i
    rw [planeSpecialize_coeff_mod hB hP]
    by_cases hi : i / B ∈ P.support
    · exact Finset.le_sup'_of_le (f := fun j => gauss v (P.coeff j)) hi (le_gauss v _ _)
    · rw [notMem_support_iff.mp hi, coeff_zero, map_zero]
      obtain ⟨j,hj⟩ := support_nonempty.mpr hp
      exact Finset.le_sup'_of_le (f := fun j => gauss v (P.coeff j)) hj (gauss_nonneg v _)
  · apply Finset.sup'_le
    intro j _
    apply gauss_le_of_forall
    intro r
    by_cases hr : r < B
    · rw [← planeSpecialize_coeff hB hP j r hr]
      exact le_gauss v _ _
    · rw [coeff_eq_zero_of_natDegree_lt ((hP j).trans_lt (by omega)), map_zero]
      exact gauss_nonneg v _

def planeCoefficientHeight (P : Polynomial (K[X])) : ℝ :=
  ((∑ᶠ v : FinitePlace K, log (planeGauss v P)) +
    ∑ w : InfinitePlace K, (w.mult : ℝ) *
      log (∑ j ∈ P.support, ∑ r ∈ (P.coeff j).support, w ((P.coeff j).coeff r))) /
    Module.finrank ℚ K

theorem coefficientHeight_planeSpecialize (hB : L < B)
    (hP : ∀ i, (P.coeff i).natDegree ≤ L) :
    coefficientHeight (planeSpecialize B P) = planeCoefficientHeight P := by
  unfold coefficientHeight planeCoefficientHeight
  simp_rw [fun v => gauss_planeSpecialize v hB hP, planeSpecialize_coeff_sum hB hP]

end Schinzel
