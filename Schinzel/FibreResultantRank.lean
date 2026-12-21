module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

/-!
# The Sylvester matrix at a singular fibre

Let n be the original degree in y. On specializing x, write f for
the remaining polynomial in y and d for its gcd with the derivative.
The columns now represent multiples of d of degree strictly below
n - 1 + deg f. Thus the rank drops by at least n - deg f + deg d.
This includes constant fibres and inseparable fibres.
-/

noncomputable section
namespace Schinzel
open Matrix Module Polynomial
open scoped Classical

variable {K : Type*} [Field K]

/-- Coefficient vectors of multiples of d, with a bound m on the
number of coefficients of the quotient. -/
private def multipleCoeffs (d : K[X]) (N m : ℕ) : degreeLT K m →ₗ[K] (Fin N → K) where
  toFun p i := (d * p.1).coeff i
  map_add' p q := by ext i; simp [mul_add]
  map_smul' c p := by ext i; simp

private theorem shifted_column_mem {f d : K[X]} (N m j n : ℕ)
    (hd : d ∣ f) (hf : f.natDegree ≤ n)
    (hb : f ≠ 0 → f.natDegree + j < m + d.natDegree) :
    (fun i : Fin N => if (i : ℕ) ∈ Set.Icc j (j+n) then f.coeff (i-j) else 0) ∈
      LinearMap.range (multipleCoeffs d N m) := by
  by_cases hn : f = 0
  · subst f
    refine ⟨0, ?_⟩
    funext i
    simp
  obtain ⟨p, hp⟩ := dvd_mul_of_dvd_left hd (X^j)
  have hne : d * p ≠ 0 := by rw [← hp]; exact mul_ne_zero hn (pow_ne_zero _ X_ne_zero)
  have he := congrArg natDegree hp
  rw [natDegree_mul_X_pow j hn, natDegree_mul (left_ne_zero_of_mul hne)
    (right_ne_zero_of_mul hne)] at he
  have hlt : p.natDegree < m := by have := hb hn; omega
  refine ⟨⟨p, mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt
    (right_ne_zero_of_mul hne)).mp hlt)⟩, ?_⟩
  funext i
  change (d * p).coeff i = _
  rw [← hp, coeff_mul_X_pow']
  simp only [Set.mem_Icc]
  rw [ite_and]
  split_ifs with h₁ h₂ <;> try rfl
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The rank loss accounts both for the points at infinity and for
the repeated roots of the specialized polynomial. -/
theorem fibre_sylvester_rank (f : K[X]) {n : ℕ} (h : f.natDegree ≤ n) (hf : f ≠ 0) :
    (sylvester f f.derivative n (n-1)).rank +
      (n - f.natDegree + (gcd f f.derivative).natDegree) ≤ n + (n-1) := by
  let d := gcd f f.derivative
  let m := (n-1) + f.natDegree - d.natDegree
  have hd : d ∣ f := gcd_dvd_left _ _
  have he : d ∣ f.derivative := gcd_dvd_right _ _
  have hg := natDegree_le_of_dvd hd hf
  have hm : m + d.natDegree = (n-1) + f.natDegree := by unfold m; omega
  let μ := multipleCoeffs d (n+(n-1)) m
  have hr : Submodule.span K (Set.range (sylvester f f.derivative n (n-1)).col) ≤
      LinearMap.range μ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change (fun i => sylvester f f.derivative n (n-1) i j) ∈ LinearMap.range μ
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      refine shifted_column_mem (n+(n-1)) m j _ he (f.natDegree_derivative_le.trans
        (Nat.sub_le_sub_right h _)) ?_
      intro hder
      have hpos : f.natDegree ≠ 0 := by
        intro h0
        exact hder (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
      have := natDegree_derivative_lt hpos
      omega
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      exact shifted_column_mem (n+(n-1)) m j _ hd h (fun _ => by omega)
  have hμ := (Submodule.finrank_mono hr).trans (LinearMap.finrank_range_le μ)
  rw [finrank_eq_card_basis (degreeLT.basis K m), Fintype.card_fin] at hμ
  rw [Matrix.rank_eq_finrank_span_cols]
  change _ + (n - f.natDegree + d.natDegree) ≤ _
  omega

end Schinzel
