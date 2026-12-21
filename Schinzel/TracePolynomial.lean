module

public import Schinzel.CommonZero

@[expose] public section

/-!
# The trace coordinate on the one-dimensional torus

Substitution of T + T⁻¹ is faithful and reflects units. Over an
algebraic closure every value of the trace coordinate is realized on
the torus, since the quadratic defining a fibre has constant term one.
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial
open scoped Polynomial

def traceMap (K : Type*) [Field K] : K[X] →+* LaurentPolynomial K :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (T 1 + T (-1))

@[simp] theorem traceMap_X (K : Type*) [Field K] :
    traceMap K Polynomial.X = T 1 + T (-1) := by
  simp [traceMap]

variable {K : Type*} [Field K]

@[simp] theorem traceMap_C (x : K) :
    traceMap K (Polynomial.C x) = LaurentPolynomial.C x := by
  simp [traceMap]

@[simp] theorem invert_traceMap (f : K[X]) : invert (traceMap K f) = traceMap K f := by
  induction f using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | monomial i x =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, traceMap_X,
      traceMap_C, map_mul, map_pow, map_add, invert_T, invert_T, neg_neg, invert_C, add_comm]

theorem eval₂_traceMap {L : Type*} [Field L] (φ : K →+* L) (x : Lˣ) (f : K[X]) :
    eval₂ φ x (traceMap K f) = f.eval₂ φ ((x : L) + (x : L)⁻¹) := by
  induction f using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, Polynomial.eval₂_add]
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, traceMap_X, traceMap_C,
      map_mul, map_pow, map_add, eval₂_C, eval₂_T, eval₂_T, zpow_one, zpow_neg_one,
      Units.val_inv_eq_inv_val, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]

theorem exists_trace_value [IsAlgClosed K] (y : K) :
    ∃ x : Kˣ, (x : K) + (x : K)⁻¹ = y := by
  let q : K[X] := Polynomial.X ^ 2 - Polynomial.C y * Polynomial.X + 1
  have hd : q.degree ≠ 0 := by
    intro h
    have hz : q.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
    simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hz
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hd
  have he : x ^ 2 - y * x + 1 = 0 := by
    simpa [Polynomial.IsRoot, q] using hx
  have hn : x ≠ 0 := by rintro rfl; simp at he
  refine ⟨Units.mk0 x hn, ?_⟩
  rw [Units.val_mk0]
  apply mul_right_cancel₀ hn
  rw [add_mul, inv_mul_cancel₀ hn, ← sq]
  exact sub_eq_zero.mp (by rw [add_sub_right_comm]; exact he)

theorem traceMap_injective (K : Type*) [Field K] : Function.Injective (traceMap K) := by
  intro f g h
  let φ := algebraMap K (AlgebraicClosure K)
  apply Polynomial.map_injective φ φ.injective
  apply Polynomial.funext
  intro y
  obtain ⟨x, rfl⟩ := exists_trace_value y
  rw [Polynomial.eval_map, Polynomial.eval_map, ← eval₂_traceMap, ← eval₂_traceMap, h]

@[simp] theorem traceMap_unit_iff {f : K[X]} : IsUnit (traceMap K f) ↔ IsUnit f := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  by_contra hu
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_eval₂_eq_zero φ f
    (mt Polynomial.isUnit_iff_degree_eq_zero.mpr hu)
  obtain ⟨x, rfl⟩ := exists_trace_value y
  apply (h.map (eval₂ φ x)).ne_zero
  rwa [eval₂_traceMap]

end Schinzel
