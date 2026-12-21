module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Descent of relations among evaluation rows

Reduction modulo H gives a coefficient matrix over K. Evaluation at
the d distinct roots is multiplication by an invertible Vandermonde
matrix. A relation over the larger field therefore gives a relation
of coefficient vectors. Applying any K-linear form to the scalars
then yields a relation over K.
-/

namespace Schinzel
open Matrix Polynomial

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] {d : ℕ}

omit [Algebra K L] in
theorem evaluation_remainder (φ : K →+* L) (H : K[X]) (hd : H.natDegree = d)
    (z : Fin d → L) (hr : ∀ j, H.eval₂ φ (z j) = 0)
    (p : K[X]) (j : Fin d) :
    p.eval₂ φ (z j) =
      ∑ k : Fin d, φ ((p % H).coeff k) * z j ^ k.val := by
  have hn : H ≠ 0 := ne_zero_of_natDegree_gt (hd.symm ▸ Nat.zero_lt_of_lt j.isLt)
  have hm : (p % H).degree < (d : WithBot ℕ) := by
    rw [← hd, ← degree_eq_natDegree hn]
    exact degree_mod_lt _ hn
  calc
    _ = (p % H).eval₂ φ (z j) := by
      rw [EuclideanDomain.mod_eq_sub_mul_div, eval₂_sub, eval₂_mul, hr, zero_mul, sub_zero]
    _ = _ := by
      rw [eval₂_eq_sum]
      exact (Polynomial.sum_fin (fun i a => φ a * z j ^ i)
        (fun _ => by simp) hm).symm

/-- A relation over an extension vanishes at every root exactly when
the corresponding relation among the coefficient rows is zero. -/
theorem evaluation_relation (H : K[X]) (hd : H.natDegree = d)
    (z : Fin d → L) (hz : Function.Injective z)
    (hr : ∀ j, H.eval₂ (algebraMap K L) (z j) = 0) (p : ι → K[X]) (c : ι → L) :
    (∀ j, (∑ i, c i * (p i).eval₂ (algebraMap K L) (z j)) = 0) ↔
      (∀ k : Fin d, (∑ i, c i * algebraMap K L (((p i) % H).coeff k)) = 0) := by
  let a (i : ι) (k : Fin d) := ((p i) % H).coeff k
  have he (j : Fin d) :
      (∑ i, c i * (p i).eval₂ (algebraMap K L) (z j)) =
        (vandermonde z *ᵥ (fun k => ∑ i, c i * algebraMap K L (a i k))) j := by
    simp_rw [evaluation_remainder (algebraMap K L) H hd z hr, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [vandermonde_apply, mul_comm, Finset.sum_mul]
  simp_rw [he]
  change (∀ j, (vandermonde z *ᵥ (fun k => ∑ i, c i * algebraMap K L (a i k))) j = 0) ↔ _
  constructor
  · intro h k
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero
      (det_vandermonde_ne_zero_iff.mpr hz) (funext h)) k
  · intro h j
    rw [show (fun k => ∑ i, c i * algebraMap K L (a i k)) = 0 from funext h,
      mulVec_zero, Pi.zero_apply]

/-- A test entirely in the coefficient field. -/
theorem remainder_independent_iff (H : K[X]) (hd : H.natDegree = d)
    (z : Fin d → L) (hz : Function.Injective z)
    (hr : ∀ j, H.eval₂ (algebraMap K L) (z j) = 0) (p : ι → K[X]) :
    LinearIndependent K (fun i (k : Fin d) => ((p i) % H).coeff k) ↔
      ∀ c : ι → K, (∀ j, (∑ i, algebraMap K L (c i) *
        (p i).eval₂ (algebraMap K L) (z j)) = 0) → ∀ i, c i = 0 := by
  rw [Fintype.linearIndependent_iff]
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, evaluation_relation H hd z hz hr p, ← map_mul, ← map_sum,
    map_eq_zero_iff _ (algebraMap K L).injective]

/-- Coefficient independence is preserved over any field containing
all the roots of H. -/
theorem evaluation_of_remainders (H : K[X]) (hd : H.natDegree = d)
    (z : Fin d → L) (hz : Function.Injective z)
    (hr : ∀ j, H.eval₂ (algebraMap K L) (z j) = 0) (p : ι → K[X])
    (h : LinearIndependent K (fun i (k : Fin d) => ((p i) % H).coeff k)) :
    LinearIndependent L (fun i j => (p i).eval₂ (algebraMap K L) (z j)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  have hzero := (evaluation_relation H hd z hz hr p c).mp fun j => by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc j
  apply (Module.forall_dual_apply_eq_zero_iff K (c i)).mp
  intro φ
  apply Fintype.linearIndependent_iff.mp h (fun j => φ (c j)) _ i
  funext k
  have hk := congrArg φ (hzero k)
  simp only [mul_comm (c _), ← Algebra.smul_def, map_sum, map_smul, smul_eq_mul, map_zero] at hk
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm (φ _)] using hk

/-- Row independence can be tested with ground-field coefficients even
when the roots of H do not lie in the ground field. -/
theorem evaluation_independent (H : K[X]) (hd : H.natDegree = d)
    (z : Fin d → L) (hz : Function.Injective z)
    (hr : ∀ j, H.eval₂ (algebraMap K L) (z j) = 0) (p : ι → K[X])
    (h : ∀ c : ι → K, (∀ j, (∑ i, algebraMap K L (c i) *
      (p i).eval₂ (algebraMap K L) (z j)) = 0) → ∀ i, c i = 0) :
    LinearIndependent L (fun i j => (p i).eval₂ (algebraMap K L) (z j)) :=
  evaluation_of_remainders H hd z hz hr p ((remainder_independent_iff H hd z hz hr p).mpr h)

end Schinzel
