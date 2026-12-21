module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

/-!
# Finite-place Gauss norms and power substitutions

We work with the absolute values normalized by the absolute ideal norm.
The radius-one Gauss norm is multiplicative and unchanged by substitution
of a positive power of the variable.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField

variable {K : Type*} [Field K] [NumberField K] (v : FinitePlace K)
  (f g : K[X])

/-- The maximum of the finite absolute values of the coefficients. -/
def gauss : ℝ := f.gaussNorm v.val 1

theorem exists_eq_gauss : ∃ i, gauss v f = v (f.coeff i) := by
  obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm v.val 1
  exact ⟨i, by simpa only [gauss, FinitePlace.coe_apply, one_pow, mul_one] using hi⟩

theorem le_gauss (i : ℕ) : v (f.coeff i) ≤ gauss v f := by
  simpa only [gauss, FinitePlace.coe_apply, one_pow, mul_one] using f.le_gaussNorm v.val (zero_le_one : (0:ℝ) ≤ 1) i

theorem gauss_le_of_forall {B : ℝ} (h : ∀ i, v (f.coeff i) ≤ B) :
    gauss v f ≤ B := by
  obtain ⟨i, hi⟩ := exists_eq_gauss v f
  exact hi.trans_le (h i)

theorem gauss_nonneg : 0 ≤ gauss v f :=
  f.gaussNorm_nonneg v.val zero_le_one

@[simp] theorem gauss_zero : gauss v 0 = 0 := Polynomial.gaussNorm_zero _ _

@[simp] theorem gauss_C (c : K) : gauss v (C c) = v c :=
  Polynomial.gaussNorm_C v.val 1 c

@[simp] theorem gauss_one : gauss v 1 = 1 := by
  simpa only [map_one] using gauss_C v 1

theorem gauss_mul : gauss v (f * g) = gauss v f * gauss v g :=
  Polynomial.gaussNorm_mul (v := v.val) v.add_le zero_lt_one f g

theorem gauss_pow (n : ℕ) : gauss v (f ^ n) = gauss v f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, gauss_one]
  | succ n ih => rw [pow_succ, gauss_mul, ih, pow_succ]

theorem gauss_expand {p : ℕ} (hp : 0 < p) :
    gauss v (expand K p f) = gauss v f := by
  apply le_antisymm
  · apply gauss_le_of_forall
    intro i
    rw [coeff_expand hp]
    split
    · exact le_gauss v f _
    · rw [map_zero]
      exact gauss_nonneg v f
  · apply gauss_le_of_forall
    intro i
    simpa only [coeff_expand_mul hp] using le_gauss v (expand K p f) (i*p)

theorem le_gauss_leadingCoeff : v f.leadingCoeff ≤ gauss v f :=
  le_gauss v f f.natDegree

variable {f g}

theorem gauss_pos (hf : f ≠ 0) : 0 < gauss v f :=
  lt_of_lt_of_le (v.val.pos (leadingCoeff_ne_zero.mpr hf)) (le_gauss_leadingCoeff v f)

theorem gauss_monic_ge_one (hf : f.Monic) : 1 ≤ gauss v f := by
  simpa only [hf.leadingCoeff, map_one] using le_gauss_leadingCoeff v f


variable (f) {L : Type*} [Field L]

theorem gauss_map_extension [Algebra K L] (w : AbsoluteValue L ℝ)
    (he : ∀ x, w (algebraMap K L x) = v x) :
    (f.map (algebraMap K L)).gaussNorm w 1 = gauss v f := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (f.map (algebraMap K L)).exists_eq_gaussNorm w 1
    rw [hi, coeff_map, he, one_pow, mul_one]
    exact le_gauss v f i
  · apply gauss_le_of_forall
    intro i
    simpa only [coeff_map, he, one_pow, mul_one] using
      (f.map (algebraMap K L)).le_gaussNorm w (zero_le_one : (0:ℝ) ≤ 1) i

theorem gaussNorm_X_sub_C (w : AbsoluteValue L ℝ) (x : L) :
    (X - C x).gaussNorm w 1 = max 1 (w x) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (X - C x).exists_eq_gaussNorm w 1
    rw [hi, one_pow, mul_one, coeff_sub, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · apply max_le
    · have h := (X - C x).le_gaussNorm w (zero_le_one : (0:ℝ) ≤ 1) 1
      rw [coeff_sub, coeff_X, coeff_C, ite_eq_left rfl, ite_eq_right (by decide), sub_zero,
        map_one, one_pow, one_mul] at h
      exact h
    · have h := (X - C x).le_gaussNorm w (zero_le_one : (0:ℝ) ≤ 1) 0
      rw [coeff_sub, coeff_X, coeff_C, ite_eq_right (by decide), ite_eq_left rfl, zero_sub,
        w.map_neg, one_pow, mul_one] at h
      exact h

private theorem place_nontrivial :
    ∃ z : v.maximalIdeal.adicCompletion K, 1 < ‖z‖ := by
  obtain ⟨a, ha, ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  let z := FinitePlace.embedding v.maximalIdeal (algebraMap (𝓞 K) K a)
  have hz : ‖z‖ < 1 := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal a).mpr ha
  have hz' : z ≠ 0 := by
    unfold z
    apply (map_ne_zero_iff _ (FinitePlace.embedding (K := K) v.maximalIdeal).injective).mpr
    exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha'
  exact ⟨z⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hz')).mpr hz⟩

/-- Extend a finite place to the algebraic closure. Embed into the
algebraic closure of the completion and pull back its spectral norm. -/
theorem exists_gauss_extension :
    ∃ w : AbsoluteValue (AlgebraicClosure K) ℝ, IsNonarchimedean w ∧
      ∀ x : K, w (algebraMap K (AlgebraicClosure K) x) = v x := by
  let E := v.maximalIdeal.adicCompletion K
  let L := AlgebraicClosure E
  let _ : NontriviallyNormedField E := .mk (place_nontrivial v)
  let φ : K →+* L := (algebraMap E L).comp (FinitePlace.embedding v.maximalIdeal)
  let _ : Algebra K L := φ.toAlgebra
  let ι : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  let N := (spectralMulAlgNorm E L).toMulRingNorm.toAbsoluteValue
  refine ⟨N.comp ι.toRingHom.injective, ?_, ?_⟩
  · intro x y
    change spectralNorm E L (ι (x+y)) ≤ max (spectralNorm E L (ι x)) (spectralNorm E L (ι y))
    rw [map_add]
    exact isNonarchimedean_spectralNorm _ _
  · intro x
    change spectralNorm E L (ι (algebraMap K (AlgebraicClosure K) x)) = v x
    rw [ι.commutes]
    change spectralNorm E L (algebraMap E L (FinitePlace.embedding v.maximalIdeal x)) = v x
    rw [spectralNorm_extends]
    exact FinitePlace.norm_embedding_eq v x

end Schinzel
