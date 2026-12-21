module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

/-!
# Discriminant of a family in a tower of number fields

For a family in E over K, combine each member with all elements of a
rational basis of K. The trace matrix of the resulting family factors
into the base trace pairing, repeated once for each member, and the
relative trace matrix acting by multiplication in K. Taking determinants
does not require the family to be a basis.
-/

namespace Schinzel
open Module Matrix

variable {K E : Type*} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem trace_matrix_mul_block (b : Basis ι ℚ K) (a : K) (i j : ι) :
    ∑ k, Algebra.traceMatrix ℚ b i k * Algebra.leftMulMatrix b a k j =
      Algebra.trace ℚ K (b i * (a * b j)) := by
  conv => rhs; rw [← b.sum_repr (a * b j), Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.leftMulMatrix_eq_repr_mul,
    mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

private theorem trace_matrix_tower (b : Basis ι ℚ K) (u : κ → E) :
    Algebra.traceMatrix ℚ (fun i : ι × κ => algebraMap K E (b i.1) * u i.2) =
      blockDiagonal (fun _ : κ => Algebra.traceMatrix ℚ b) *
        reindex (Equiv.prodComm κ ι) (Equiv.prodComm κ ι)
          (comp κ κ ι ι ℚ ((Algebra.traceMatrix K u).map
            (Algebra.leftMulMatrix b).toRingHom)) := by
  let _ : Module.Finite K E := Module.Finite.of_restrictScalars_finite ℚ K E
  ext ⟨i, r⟩ ⟨j, s⟩ : 2
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockDiagonal_apply', ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  change Algebra.trace ℚ E (algebraMap K E (b i) * u r * (algebraMap K E (b j) * u s)) =
    ∑ k, Algebra.traceMatrix ℚ b i k *
      Algebra.leftMulMatrix b (Algebra.trace K E (u r * u s)) k j
  have hm : algebraMap K E (b i) * u r * (algebraMap K E (b j) * u s) =
      (b i * b j) • (u r * u s) := by
    rw [Algebra.smul_def, map_mul]
    ac_rfl
  rw [trace_matrix_mul_block, ← Algebra.trace_trace (S := K), hm, map_smul, smul_eq_mul]
  congr 1
  ac_rfl

/-- The tower formula for a family, allowing dependent members. -/
theorem discr_tower_family (b : Basis ι ℚ K) (u : κ → E) :
    Algebra.discr ℚ (fun i : ι × κ => algebraMap K E (b i.1) * u i.2) =
      (Algebra.discr ℚ b)^Fintype.card κ * Algebra.norm ℚ (Algebra.discr K u) := by
  rw [Algebra.discr_def, trace_matrix_tower, det_mul, det_blockDiagonal, det_reindex_self,
    ← Matrix.det_det, Finset.prod_const, Finset.card_univ, Algebra.norm_eq_matrix_det b]
  rfl

end Schinzel
